use ark_ec::{pairing::Pairing, AffineRepr, CurveGroup};
use ark_ff::{Field, One, PrimeField, UniformRand, Zero};
use ark_poly::{univariate::DensePolynomial, DenseUVPolynomial, Polynomial};
use ark_poly_commit::kzg10::{Powers, KZG10};
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};
use ark_std::rand::Rng;
use rand::thread_rng;
use std::borrow::Cow;
use std::collections::HashSet;

use crate::error::{AccumulatorError, AccumulatorResult};
use crate::groups::bilinear_group::BilinearG1;
use crate::nizk;
use crate::traits::{Accumulator, Group, PrivatelyDelegatableAccumulator};

#[derive(Clone, Debug, PartialEq, CanonicalSerialize, CanonicalDeserialize)]
pub struct MembershipProof<E: Pairing> {
    pub pi: E::G1Affine,
}

#[derive(Clone, Debug, PartialEq, CanonicalSerialize, CanonicalDeserialize)]
pub struct NonMembershipProof<E: Pairing> {
    pub y: E::ScalarField,
    pub b: E::G1Affine,
}

#[derive(Clone, Debug)]
pub struct ProverMembershipProof<E: Pairing> {
    pub proof: MembershipProof<E>,
    pub element: E::ScalarField,
    pub witness_poly: DensePolynomial<E::ScalarField>,
}

#[derive(Clone, Debug)]
pub struct BlindedMembershipBundle<E: Pairing> {
    pub pi_blinded: E::G1Affine,
    pub crs_prime: Vec<E::G1Affine>,
    pub poly_s: DensePolynomial<E::ScalarField>,
}

#[derive(Clone, Debug)]
pub struct UpdatedBlindedMembershipBundle<E: Pairing> {
    pub pi_prime: E::G1Affine,
    pub q_star: DensePolynomial<E::ScalarField>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum MembershipUpdateAux<E: Pairing> {
    PoeEq(
        (
            E::G1Affine,
            E::G1Affine,
            E::G1Affine,
            E::ScalarField,
            E::G1Affine,
        ),
    ),
    Dleq((E::ScalarField, E::ScalarField)),
}

#[derive(Clone, Debug)]
pub struct BlindedNonMembershipBundle<E: Pairing> {
    pub crs_prime: (E::G1Affine, E::G1Affine),
    pub y_prime: E::ScalarField,
    pub r: E::ScalarField,
    pub element: E::ScalarField,
    pub acc_t: E::G1Affine,
}

#[derive(Clone, Debug)]
pub struct UpdatedBlindedNonMembershipBundle<E: Pairing> {
    pub q_prime: E::G1Affine,
    pub y_prime_t_prime: E::ScalarField,
    pub g2_sn_plus_one: E::G2Affine,
    pub y_prime_t: E::ScalarField,
    pub element: E::ScalarField,
}

#[derive(Clone, Debug)]
pub struct BilinearAccumulator<E: Pairing> {
    pub group: BilinearG1<E>,
    acc: E::G1Affine,
    poly: DensePolynomial<E::ScalarField>,
    elements: HashSet<E::ScalarField>,
}

impl<E: Pairing> BilinearAccumulator<E> {
    pub fn setup<R: Rng>(rng: &mut R, max_elements: usize) -> BilinearAccumulator<E> {
        let group = BilinearG1::<E>::new(rng, max_elements);
        let poly = DensePolynomial::from_coefficients_vec(vec![E::ScalarField::one()]);
        let acc = group.crs_g1[0];

        BilinearAccumulator {
            group,
            acc,
            poly,
            elements: HashSet::new(),
        }
    }

    pub fn setup_trapdoorless<R: Rng>(rng: &mut R, max_elements: usize) -> BilinearAccumulator<E> {
        Self::new(BilinearG1::<E>::new_trapdoorless(rng, max_elements))
    }

    pub fn value(&self) -> &E::G1Affine {
        &self.acc
    }

    pub fn add_raw(&mut self, element: &E::ScalarField) -> bool {
        if self.elements.contains(&element) {
            return false;
        }
        Self::mul_by_x_minus_c(&mut self.poly, element);
        self.acc = self.kzg_com(None, &self.poly);
        self.elements.insert(element.to_owned());
        true
    }

    pub fn add_batch_raw(&mut self, elements: &[E::ScalarField]) -> usize {
        let mut added = 0;
        for element in elements {
            if self.elements.insert(*element) {
                Self::mul_by_x_minus_c(&mut self.poly, element);
                added += 1;
            }
        }
        if added > 0 {
            self.acc = self.kzg_com(None, &self.poly);
        }
        added
    }

    pub fn del_raw(&mut self, element: E::ScalarField) -> bool {
        if !self.elements.contains(&element) {
            return false;
        }
        let (q, r) = Self::syn_div(&self.poly, &element);
        debug_assert!(r.is_zero(), "element is a root; r must be 0");
        self.poly = q;
        self.acc = self.kzg_com(None, &self.poly);
        self.elements.remove(&element);
        true
    }

    pub fn mem_proof_create_raw(&self, element: E::ScalarField) -> Option<MembershipProof<E>> {
        if !self.elements.contains(&element) {
            return None;
        }
        let (q, _) = Self::syn_div(&self.poly, &element);
        Some(MembershipProof {
            pi: self.kzg_com(None, &q),
        })
    }

    pub fn non_mem_proof_create_raw(
        &self,
        element: E::ScalarField,
    ) -> Option<NonMembershipProof<E>> {
        if self.elements.contains(&element) {
            return None;
        }
        let (q, r) = Self::syn_div(&self.poly, &element);
        Some(NonMembershipProof {
            y: r,
            b: self.kzg_com(None, &q),
        })
    }

    pub fn mem_ver_raw(&self, proof: &MembershipProof<E>, element: E::ScalarField) -> bool {
        let g2 = self.group.crs_g2[0];
        let g2_tau = self.group.crs_g2[1];

        let rest = -(self.acc.into_group() + proof.pi * element);
        E::multi_pairing([proof.pi, rest.into_affine()], [g2_tau, g2]).is_zero()
    }

    pub fn non_mem_ver_raw(&self, proof: &NonMembershipProof<E>, element: E::ScalarField) -> bool {
        let g1 = self.group.crs_g1[0];
        let g2 = self.group.crs_g2[0];
        let g2_tau = self.group.crs_g2[1];

        let rest = g1 * proof.y - proof.b * element - self.acc.into_group();
        E::multi_pairing([proof.b, rest.into_affine()], [g2_tau, g2]).is_zero()
    }

    pub fn blind_mem_proof_raw<R: Rng>(
        &self,
        rng: &mut R,
        q: &DensePolynomial<E::ScalarField>,
        k: usize,
    ) -> Option<(Vec<E::G1Affine>, E::ScalarField)> {
        let r = E::ScalarField::rand(rng);
        let mut crs_prime = Vec::with_capacity(k);
        for i in 0..=k {
            let mut coeffs = vec![E::ScalarField::zero(); i];
            coeffs.extend(q.coeffs().iter().map(|c| *c * r));
            let r_xi_q = DensePolynomial::from_coefficients_vec(coeffs);
            crs_prime.push(self.kzg_com(None, &r_xi_q));
        }
        Some((crs_prime, r))
    }

    /// Same output as [`Self::blind_mem_proof_raw`], given `shifts[j] = [tau^j s(tau)]_1` for `s = (X - element) q`.
    pub fn blind_mem_proof_from_shifts_raw<R: Rng>(
        rng: &mut R,
        pi: &E::G1Affine,
        element: &E::ScalarField,
        shifts: &[E::G1Affine],
        k: usize,
    ) -> Option<(Vec<E::G1Affine>, E::ScalarField)> {
        if shifts.len() < k {
            return None;
        }
        let r = E::ScalarField::rand(rng);
        let mut crs_prime: Vec<E::G1> = Vec::with_capacity(k + 1);
        crs_prime.push(*pi * r);
        for i in 1..=k {
            let next = shifts[i - 1] * r + crs_prime[i - 1] * *element;
            crs_prime.push(next);
        }
        Some((E::G1::normalize_batch(&crs_prime), r))
    }

    pub fn blind_mem_proof_upd_raw(
        &self,
        pi: &E::G1Affine,
        acc_t: &E::G1Affine,
        crs_prime: &[E::G1Affine],
        q_star: &DensePolynomial<E::ScalarField>,
        powers_acc_t: &[E::G1Affine],
    ) -> (E::G1Affine, MembershipUpdateAux<E>)
    where
        E::ScalarField: PrimeField,
    {
        let acc_t_prime = self.acc;

        if let Some(tau) = self.group.tau() {
            let delta = q_star.evaluate(tau);
            let pi_prime = (*pi * delta).into_affine();
            let dleq_proof =
                nizk::BilinearNIZK::prove_dleq::<E>(pi, &pi_prime, acc_t, &acc_t_prime, &delta);
            return (pi_prime, MembershipUpdateAux::Dleq(dleq_proof));
        }

        let pi_prime = self.kzg_com(Some(crs_prime), q_star);

        let required_len = q_star.coeffs().len();

        assert!(
            powers_acc_t.len() >= required_len,
            "powers_acc_t must have at least {} elements",
            required_len
        );

        let powers_for_acc_t = Powers::<E> {
            powers_of_g: Cow::Borrowed(&powers_acc_t[..required_len]),
            powers_of_gamma_g: Cow::Borrowed(&[]),
        };

        let powers_for_pi = Powers::<E> {
            powers_of_g: Cow::Borrowed(&crs_prime[..required_len]),
            powers_of_gamma_g: Cow::Borrowed(&[]),
        };

        let powers_for_g1 = Powers::<E> {
            powers_of_g: Cow::Borrowed(&self.group.crs_g1[..required_len]),
            powers_of_gamma_g: Cow::Borrowed(&[]),
        };

        let poe_eq_proof = nizk::BilinearNIZK::prove_poe_eq::<E>(
            &powers_for_acc_t,
            &powers_for_pi,
            &powers_for_g1,
            acc_t,
            &acc_t_prime,
            pi,
            &pi_prime,
            q_star,
        )
        .expect("PoEEq proof creation failed");

        (pi_prime, MembershipUpdateAux::PoeEq(poe_eq_proof))
    }

    pub fn shift_com(
        &self,
        poly: &DensePolynomial<E::ScalarField>,
        len: usize,
    ) -> Vec<E::G1Affine> {
        let mut shifted_coms = Vec::with_capacity(len);
        for i in 0..len {
            let mut coeffs = vec![E::ScalarField::zero(); i];
            coeffs.extend(poly.coeffs().iter().copied());
            let shifted = DensePolynomial::from_coefficients_vec(coeffs);
            shifted_coms.push(self.kzg_com(None, &shifted));
        }
        shifted_coms
    }

    pub fn ver_blind_mem_proof_upd_raw(
        &self,
        pi: &E::G1Affine,
        pi_prime: &E::G1Affine,
        acc_t: &E::G1Affine,
        delta: &DensePolynomial<E::ScalarField>,
        aux: &MembershipUpdateAux<E>,
    ) -> bool
    where
        E::ScalarField: PrimeField,
    {
        let acc_t_prime = &self.acc;
        let g1 = &self.group.crs_g1[0];
        let g2 = &self.group.crs_g2[0];
        let g2_s = &self.group.crs_g2[1];

        match aux {
            MembershipUpdateAux::PoeEq(poe_eq_proof) => nizk::BilinearNIZK::verify_poe_eq::<E>(
                g1,
                acc_t,
                acc_t_prime,
                pi,
                pi_prime,
                g2,
                g2_s,
                delta,
                poe_eq_proof,
            ),
            MembershipUpdateAux::Dleq(dleq_proof) => {
                nizk::BilinearNIZK::verify_dleq::<E>(pi, pi_prime, acc_t, acc_t_prime, dleq_proof)
            }
        }
    }

    pub fn unblind_mem_proof_raw(pi_prime: &E::G1Affine, r: &E::ScalarField) -> E::G1Affine {
        let r_inv = r.inverse().expect("r must be nonzero");
        (pi_prime.into_group() * r_inv).into_affine()
    }

    pub fn blind_non_mem_proof_raw(
        &self,
        proof: &NonMembershipProof<E>,
        element: E::ScalarField,
    ) -> (
        (
            (<E as Pairing>::G1Affine, <E as Pairing>::G1Affine),
            <E as Pairing>::ScalarField,
        ),
        <E as Pairing>::ScalarField,
    ) {
        let mut rng = thread_rng();
        let r = E::ScalarField::rand(&mut rng);

        let (q_poly, rem) = Self::syn_div(&self.poly, &element);
        debug_assert_eq!(
            rem, proof.y,
            "proof scalar must match reminder from division"
        );
        let mut x_q_coeffs = vec![E::ScalarField::zero()];
        x_q_coeffs.extend(q_poly.coeffs().iter().copied());
        let x_q = DensePolynomial::from_coefficients_vec(x_q_coeffs);
        let b_tau = self.kzg_com(None, &x_q);

        let crs_prime = (
            (proof.b.into_group() * r).into_affine(),
            (b_tau.into_group() * r).into_affine(),
        );

        let blinded_non_mem_proof = (crs_prime, r * proof.y);
        (blinded_non_mem_proof, r)
    }

    pub fn blind_non_mem_proof_upd_raw(
        &self,
        blinded_non_mem_proof: &(
            (<E as Pairing>::G1Affine, <E as Pairing>::G1Affine),
            <E as Pairing>::ScalarField,
        ),
        _acc_t: &E::G1Affine,
        sn_plus_one: &E::ScalarField,
    ) -> ((E::G1Affine, E::ScalarField), E::G2Affine) {
        let (crs_prime, y_prime) = blinded_non_mem_proof;
        let q_prime = (crs_prime.1.into_group()
            - crs_prime.0.into_group() * sn_plus_one.to_owned())
        .into_affine();

        let y_prime_t_prime = y_prime.to_owned() * sn_plus_one.to_owned();

        let g2 = self.group.crs_g2[0];

        let g2_sn_plus_one = (g2.into_group() * sn_plus_one.to_owned()).into_affine();

        ((q_prime, y_prime_t_prime), g2_sn_plus_one)
    }

    pub fn ver_blind_non_mem_proof_upd_raw(
        &self,
        acc_t: &E::G1Affine,
        blinded_non_mem_proof: &(
            (<E as Pairing>::G1Affine, <E as Pairing>::G1Affine),
            <E as Pairing>::ScalarField,
        ),
        upd_blinded_non_mem_proof: &(<E as Pairing>::G1Affine, <E as Pairing>::ScalarField),
        g2_sn_plus_one: &E::G2Affine,
    ) -> bool
    where
        E::ScalarField: PrimeField,
    {
        let acc_t_prime = &self.acc;
        let g2 = self.group.crs_g2[0];
        let g2_tau = self.group.crs_g2[1];

        let (crs_prime, _) = blinded_non_mem_proof;
        let (q_prime, _) = upd_blinded_non_mem_proof;

        let g2_tau_minus_sn_plus_one =
            (g2_tau.into_group() - g2_sn_plus_one.into_group()).into_affine();

        // e(acc_t, [tau - s_{n+1}]_2) == e(acc_t', g2)
        let acc_update_ok = E::multi_pairing(
            [*acc_t, (-acc_t_prime.into_group()).into_affine()],
            [g2_tau_minus_sn_plus_one, g2],
        )
        .is_zero();
        if !acc_update_ok {
            return false;
        }

        // e(q', g2) * e(crs'_0, [s_{n+1}]_2) == e(crs'_1, g2)
        let q_minus_crs1 = (q_prime.into_group() - crs_prime.1.into_group()).into_affine();
        E::multi_pairing([q_minus_crs1, crs_prime.0], [g2, *g2_sn_plus_one]).is_zero()
    }

    pub fn unblind_non_mem_proof_raw(
        &self,
        blinded_non_mem_proof: &(E::G1Affine, E::ScalarField),
        st: &(E::ScalarField, E::ScalarField),
        element: E::ScalarField,
    ) -> NonMembershipProof<E> {
        let (q_prime, y_prime_t_prime) = &blinded_non_mem_proof;
        let (r, y_prime_t) = st;
        let r_inv = r.inverse().expect("r must be nonzero");
        let g1 = self.group.crs_g1[0];

        let y_t = y_prime_t.to_owned() * r_inv;
        let q = (q_prime.into_group() * r_inv + g1.into_group() * y_t).into_affine();
        let y_t_prime = y_t * element.to_owned() - (y_prime_t_prime.to_owned() * r_inv);

        NonMembershipProof { b: q, y: y_t_prime }
    }

    fn kzg_com(
        &self,
        crs: Option<&[E::G1Affine]>,
        poly: &DensePolynomial<E::ScalarField>,
    ) -> E::G1Affine {
        let powers = if let Some(custom_crs) = crs {
            Powers::<E> {
                powers_of_g: Cow::Borrowed(custom_crs),
                powers_of_gamma_g: Cow::Borrowed(&[]),
            }
        } else {
            Powers::<E> {
                powers_of_g: Cow::Borrowed(&self.group.crs_g1),
                powers_of_gamma_g: Cow::Borrowed(&[]),
            }
        };

        let (com, _) = KZG10::commit(&powers, poly, None, None).expect("Commitment failed");
        com.0
    }

    fn mul_by_x_minus_c(poly: &mut DensePolynomial<E::ScalarField>, c: &E::ScalarField) {
        let coeffs = &mut poly.coeffs;
        coeffs.push(E::ScalarField::zero());
        for i in (1..coeffs.len()).rev() {
            coeffs[i] = coeffs[i - 1] - *c * coeffs[i];
        }
        coeffs[0] = -*c * coeffs[0];
    }

    fn syn_div(
        poly: &DensePolynomial<E::ScalarField>,
        c: &E::ScalarField,
    ) -> (DensePolynomial<E::ScalarField>, E::ScalarField) {
        let coeffs = poly.coeffs();
        if coeffs.len() <= 1 {
            let r = coeffs.first().copied().unwrap_or_else(E::ScalarField::zero);
            return (DensePolynomial::zero(), r);
        }
        let n = coeffs.len();
        // work high-to-low
        let mut q = vec![E::ScalarField::zero(); n - 1];
        q[n - 2] = coeffs[n - 1];
        for i in (0..n - 2).rev() {
            q[i] = coeffs[i + 1] + *c * q[i + 1];
        }
        let r = coeffs[0] + *c * q[0];
        (DensePolynomial::from_coefficients_vec(q), r)
    }
}

impl<E: Pairing> Accumulator for BilinearAccumulator<E>
where
    E::ScalarField: PrimeField,
{
    type Group = BilinearG1<E>;
    type Element = E::ScalarField;
    type MembershipProof = ProverMembershipProof<E>;
    type NonMembershipProof = NonMembershipProof<E>;

    fn new(group: Self::Group) -> Self {
        let acc = group.crs_g1[0];
        Self {
            group,
            acc,
            poly: DensePolynomial::from_coefficients_vec(vec![E::ScalarField::one()]),
            elements: HashSet::new(),
        }
    }

    fn add(&mut self, element: &Self::Element) -> <Self::Group as Group>::Exponent {
        BilinearAccumulator::<E>::add_raw(self, element);
        *element
    }

    fn del(&mut self, element: &Self::Element) {
        BilinearAccumulator::<E>::del_raw(self, *element);
    }

    fn value(&self) -> &<Self::Group as Group>::Element {
        &self.acc
    }

    fn mem_proof_create(
        &self,
        element: &<Self::Group as Group>::Exponent,
    ) -> AccumulatorResult<Self::MembershipProof> {
        if !self.elements.contains(element) {
            return Err(AccumulatorError::ElementNotInSet);
        }
        let (witness_poly, _) = Self::syn_div(&self.poly, element);
        let pi = self.kzg_com(None, &witness_poly);
        Ok(ProverMembershipProof {
            proof: MembershipProof { pi },
            element: *element,
            witness_poly,
        })
    }

    fn mem_ver(
        &self,
        proof: &Self::MembershipProof,
        element: &<Self::Group as Group>::Exponent,
    ) -> bool {
        BilinearAccumulator::<E>::mem_ver_raw(self, &proof.proof, *element)
    }

    fn non_mem_proof_create(
        &self,
        element: &Self::Element,
    ) -> AccumulatorResult<Self::NonMembershipProof> {
        BilinearAccumulator::<E>::non_mem_proof_create_raw(self, *element)
            .ok_or(AccumulatorError::NotCoprime)
    }

    fn non_mem_ver(&self, proof: &Self::NonMembershipProof, element: &Self::Element) -> bool {
        BilinearAccumulator::<E>::non_mem_ver_raw(self, proof, *element)
    }
}

impl<E: Pairing> PrivatelyDelegatableAccumulator for BilinearAccumulator<E>
where
    E::ScalarField: PrimeField,
{
    type BlindedMembershipProof = BlindedMembershipBundle<E>;
    type MembershipBlindingFactor = E::ScalarField;
    type UpdatedBlindedMembershipProof = UpdatedBlindedMembershipBundle<E>;
    type MembershipUpdateAux = MembershipUpdateAux<E>;
    type BlindedNonMembershipProof = BlindedNonMembershipBundle<E>;
    type UpdatedBlindedNonMembershipProof = UpdatedBlindedNonMembershipBundle<E>;
    type Delta = Vec<E::ScalarField>;

    fn blind_mem_proof(
        &self,
        proof: &Self::MembershipProof,
    ) -> (Self::BlindedMembershipProof, Self::MembershipBlindingFactor) {
        let mut rng = thread_rng();
        let (crs_prime, r) = if self.group.tau().is_some() {
            let r = E::ScalarField::rand(&mut rng);
            (vec![(proof.proof.pi * r).into_affine()], r)
        } else {
            let k = self
                .group
                .crs_g1
                .len()
                .saturating_sub(self.poly.coeffs().len());
            BilinearAccumulator::<E>::blind_mem_proof_raw(self, &mut rng, &proof.witness_poly, k)
                .expect("blind_mem_proof returns Some for any polynomial")
        };
        let pi_blinded = crs_prime[0];
        let bundle = BlindedMembershipBundle {
            pi_blinded,
            crs_prime,
            poly_s: self.poly.clone(),
        };
        (bundle, r)
    }

    fn blind_mem_proof_upd(
        &self,
        acc_t: &<Self::Group as Group>::Element,
        blinded_proof: &Self::BlindedMembershipProof,
        delta: &Self::Delta,
    ) -> AccumulatorResult<(
        Self::UpdatedBlindedMembershipProof,
        Self::MembershipUpdateAux,
        <Self::Group as Group>::Element,
    )> {
        let mut q_star = DensePolynomial::from_coefficients_vec(vec![E::ScalarField::one()]);
        for xi in delta {
            Self::mul_by_x_minus_c(&mut q_star, xi);
        }
        let powers_acc_t = if self.group.tau().is_some() {
            Vec::new()
        } else {
            self.shift_com(&blinded_proof.poly_s, q_star.coeffs().len())
        };
        let (pi_prime, aux) = BilinearAccumulator::<E>::blind_mem_proof_upd_raw(
            self,
            &blinded_proof.pi_blinded,
            acc_t,
            &blinded_proof.crs_prime,
            &q_star,
            &powers_acc_t,
        );
        Ok((
            UpdatedBlindedMembershipBundle { pi_prime, q_star },
            aux,
            self.acc,
        ))
    }

    fn ver_blind_mem_proof_upd(
        &self,
        acc_t: &<Self::Group as Group>::Element,
        blinded_proof: &Self::BlindedMembershipProof,
        upd_blinded_proof: &Self::UpdatedBlindedMembershipProof,
        aux: &Self::MembershipUpdateAux,
    ) -> bool {
        BilinearAccumulator::<E>::ver_blind_mem_proof_upd_raw(
            self,
            &blinded_proof.pi_blinded,
            &upd_blinded_proof.pi_prime,
            acc_t,
            &upd_blinded_proof.q_star,
            aux,
        )
    }

    fn unblind_mem_proof(
        &self,
        blinded_proof: &Self::BlindedMembershipProof,
        st: &Self::MembershipBlindingFactor,
    ) -> Self::MembershipProof {
        let pi = BilinearAccumulator::<E>::unblind_mem_proof_raw(&blinded_proof.pi_blinded, st);
        ProverMembershipProof {
            proof: MembershipProof { pi },
            element: E::ScalarField::zero(),
            witness_poly: DensePolynomial::zero(),
        }
    }

    fn blind_non_mem_proof(&self, element: &Self::Element) -> Self::BlindedNonMembershipProof {
        let proof = BilinearAccumulator::<E>::non_mem_proof_create_raw(self, *element)
            .expect("blind_non_mem_proof: element must not currently be a member");
        let (((b_r, b_tau_r), y_prime), r) =
            BilinearAccumulator::<E>::blind_non_mem_proof_raw(self, &proof, *element);
        BlindedNonMembershipBundle {
            crs_prime: (b_r, b_tau_r),
            y_prime,
            r,
            element: *element,
            acc_t: self.acc,
        }
    }

    fn blind_non_mem_proof_upd(
        &self,
        blinded_non_mem_proof: &Self::BlindedNonMembershipProof,
        delta: &Self::Delta,
    ) -> AccumulatorResult<Self::UpdatedBlindedNonMembershipProof> {
        if delta.len() != 1 {
            return Err(AccumulatorError::NotCoprime);
        }
        let sn_plus_one = delta[0];
        let blinded_inner = (
            blinded_non_mem_proof.crs_prime,
            blinded_non_mem_proof.y_prime,
        );
        let ((q_prime, y_prime_t_prime), g2_sn_plus_one) =
            BilinearAccumulator::<E>::blind_non_mem_proof_upd_raw(
                self,
                &blinded_inner,
                &blinded_non_mem_proof.acc_t,
                &sn_plus_one,
            );
        Ok(UpdatedBlindedNonMembershipBundle {
            q_prime,
            y_prime_t_prime,
            g2_sn_plus_one,
            y_prime_t: blinded_non_mem_proof.y_prime,
            element: blinded_non_mem_proof.element,
        })
    }

    fn ver_blind_non_mem_proof_upd(
        &self,
        _acc_t_prime: &<Self::Group as Group>::Element,
        blinded_non_mem_proof: &Self::BlindedNonMembershipProof,
        upd_blinded_non_mem_proof: &Self::UpdatedBlindedNonMembershipProof,
    ) -> bool {
        let blinded_inner = (
            blinded_non_mem_proof.crs_prime,
            blinded_non_mem_proof.y_prime,
        );
        let upd_inner = (
            upd_blinded_non_mem_proof.q_prime,
            upd_blinded_non_mem_proof.y_prime_t_prime,
        );
        BilinearAccumulator::<E>::ver_blind_non_mem_proof_upd_raw(
            self,
            &blinded_non_mem_proof.acc_t,
            &blinded_inner,
            &upd_inner,
            &upd_blinded_non_mem_proof.g2_sn_plus_one,
        )
    }

    fn unblind_non_mem_proof(
        &self,
        st: &<Self::Group as Group>::Exponent,
        upd_blinded_non_mem_proof: &Self::UpdatedBlindedNonMembershipProof,
    ) -> Self::NonMembershipProof {
        let upd_inner = (
            upd_blinded_non_mem_proof.q_prime,
            upd_blinded_non_mem_proof.y_prime_t_prime,
        );
        let st_pair = (*st, upd_blinded_non_mem_proof.y_prime_t);
        BilinearAccumulator::<E>::unblind_non_mem_proof_raw(
            self,
            &upd_inner,
            &st_pair,
            upd_blinded_non_mem_proof.element,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ark_bls12_381::Bls12_381;

    #[test]
    fn mem_ver_passes_for_member() {
        use ark_std::test_rng;
        let mut acc = BilinearAccumulator::<Bls12_381>::setup(&mut test_rng(), 16);
        let elements: Vec<ark_bls12_381::Fr> = (1u64..=4).map(ark_bls12_381::Fr::from).collect();
        for e in &elements {
            acc.add_raw(e);
        }
        let proof = acc
            .mem_proof_create_raw(elements[2])
            .expect("Membership proof creation failed");
        assert!(acc.mem_ver_raw(&proof, elements[2]));
    }

    #[test]
    fn non_mem_ver_passes_for_non_member() {
        use ark_std::test_rng;
        let mut acc = BilinearAccumulator::<Bls12_381>::setup(&mut test_rng(), 16);
        let elements: Vec<ark_bls12_381::Fr> = (1u64..=4).map(ark_bls12_381::Fr::from).collect();
        for e in &elements {
            acc.add_raw(e);
        }
        let proof = acc
            .non_mem_proof_create_raw(ark_bls12_381::Fr::from(666))
            .expect("Non-membership proof creation failed");
        assert!(acc.non_mem_ver_raw(&proof, ark_bls12_381::Fr::from(666)));
    }

    #[test]
    fn mem_ver_not_pass_for_non_member() {
        use ark_std::test_rng;
        let mut acc = BilinearAccumulator::<Bls12_381>::setup(&mut test_rng(), 16);
        let elements: Vec<ark_bls12_381::Fr> = (1u64..=4).map(ark_bls12_381::Fr::from).collect();
        for e in &elements {
            acc.add_raw(e);
        }
        assert_eq!(acc.mem_proof_create_raw(ark_bls12_381::Fr::from(666)), None);
    }

    #[test]
    fn non_mem_ver_not_pass_for_member() {
        use ark_std::test_rng;
        let mut acc = BilinearAccumulator::<Bls12_381>::setup(&mut test_rng(), 16);
        let elements: Vec<ark_bls12_381::Fr> = (1u64..=4).map(ark_bls12_381::Fr::from).collect();
        for e in &elements {
            acc.add_raw(e);
        }
        assert_eq!(acc.non_mem_proof_create_raw(elements[2]), None);
    }

    #[test]
    pub fn test_syn_div() {
        let poly = DensePolynomial::<ark_bls12_381::Fr>::from_coefficients_vec(vec![
            -ark_bls12_381::Fr::from(42u64),
            ark_bls12_381::Fr::from(0u64),
            -ark_bls12_381::Fr::from(12u64),
            ark_bls12_381::Fr::from(1u64),
        ]);
        let d = ark_bls12_381::Fr::from(3u64);
        let (q, r) = BilinearAccumulator::<Bls12_381>::syn_div(&poly, &d);
        let res = DensePolynomial::<ark_bls12_381::Fr>::from_coefficients_vec(vec![
            -ark_bls12_381::Fr::from(27u64),
            -ark_bls12_381::Fr::from(9u64),
            ark_bls12_381::Fr::from(1u64),
        ]);
        assert_eq!(q, res);
        assert_eq!(r, -ark_bls12_381::Fr::from(123u64));
    }

    #[test]
    pub fn test_blind_upd_mem_proof_after_additions() {
        use ark_std::test_rng;
        let mut acc = BilinearAccumulator::<Bls12_381>::setup_trapdoorless(&mut test_rng(), 16);

        let initial_elements: Vec<ark_bls12_381::Fr> =
            (1u64..=3).map(ark_bls12_381::Fr::from).collect();
        for e in &initial_elements {
            acc.add_raw(e);
        }
        let element = initial_elements[1];
        let _proof = acc
            .mem_proof_create_raw(element)
            .expect("Membership proof creation failed");
        let acc_t = acc.value().clone();

        let s = initial_elements.iter().fold(
            DensePolynomial::from_coefficients_vec(vec![ark_bls12_381::Fr::one()]),
            |acc, xi| {
                let factor =
                    DensePolynomial::from_coefficients_vec(vec![-*xi, ark_bls12_381::Fr::one()]);
                &acc * &factor
            },
        );
        let (q, _) = BilinearAccumulator::<Bls12_381>::syn_div(&s, &element);

        let added_elements: Vec<ark_bls12_381::Fr> =
            (4u64..=5).map(ark_bls12_381::Fr::from).collect();
        let num_added = added_elements.len();

        let (crs_prime, r) = acc
            .blind_mem_proof_raw(&mut test_rng(), &q, num_added)
            .expect("Blind membership proof creation failed");
        let pi_blinded = crs_prime
            .first()
            .copied()
            .expect("blinded CRS must include base term");

        for e in &added_elements {
            acc.add_raw(e);
        }

        let q_star = added_elements.iter().fold(
            DensePolynomial::from_coefficients_vec(vec![ark_bls12_381::Fr::one()]),
            |acc, xi| {
                let factor =
                    DensePolynomial::from_coefficients_vec(vec![-*xi, ark_bls12_381::Fr::one()]);
                &acc * &factor
            },
        );

        let powers_acc_t = acc.shift_com(&s, q_star.coeffs().len());

        let (pi_prime, poe_eq_proof) =
            acc.blind_mem_proof_upd_raw(&pi_blinded, &acc_t, &crs_prime, &q_star, &powers_acc_t);
        assert!(matches!(poe_eq_proof, MembershipUpdateAux::PoeEq(_)));

        assert!(acc.ver_blind_mem_proof_upd_raw(
            &pi_blinded,
            &pi_prime,
            &acc_t,
            &q_star,
            &poe_eq_proof,
        ));

        let pi = BilinearAccumulator::<Bls12_381>::unblind_mem_proof_raw(&pi_prime, &r);
        let updated_proof = MembershipProof { pi };

        assert!(acc.mem_ver_raw(&updated_proof, element));
    }

    #[test]
    fn test_blind_upd_mem_proof_with_trapdoor() {
        use ark_bls12_381::Fr;
        use ark_std::test_rng;
        let mut acc = BilinearAccumulator::<Bls12_381>::setup(&mut test_rng(), 16);
        acc.add_batch_raw(&[Fr::from(1u64), Fr::from(2u64), Fr::from(3u64)]);
        let element = Fr::from(2u64);
        let (q, _) = BilinearAccumulator::<Bls12_381>::syn_div(&acc.poly, &element);
        let (crs_prime, r) = acc.blind_mem_proof_raw(&mut test_rng(), &q, 0).unwrap();
        let pi_blinded = crs_prime[0];
        let acc_t = *acc.value();

        let added = [Fr::from(4u64), Fr::from(5u64)];
        acc.add_batch_raw(&added);
        let mut q_star = DensePolynomial::from_coefficients_vec(vec![Fr::one()]);
        for x in &added {
            BilinearAccumulator::<Bls12_381>::mul_by_x_minus_c(&mut q_star, x);
        }

        let (pi_prime, aux) =
            acc.blind_mem_proof_upd_raw(&pi_blinded, &acc_t, &crs_prime, &q_star, &[]);
        assert!(matches!(aux, MembershipUpdateAux::Dleq(_)));
        assert!(acc.ver_blind_mem_proof_upd_raw(&pi_blinded, &pi_prime, &acc_t, &q_star, &aux));

        let bad_pi_prime = (pi_prime.into_group() + acc.group.crs_g1[0]).into_affine();
        assert!(!acc.ver_blind_mem_proof_upd_raw(
            &pi_blinded,
            &bad_pi_prime,
            &acc_t,
            &q_star,
            &aux
        ));

        let pi = BilinearAccumulator::<Bls12_381>::unblind_mem_proof_raw(&pi_prime, &r);
        assert_eq!(
            Some(MembershipProof { pi }),
            acc.mem_proof_create_raw(element)
        );
    }

    #[test]
    pub fn test_blind_upd_non_mem_proof_after_additions() {
        use ark_std::test_rng;
        let mut acc = BilinearAccumulator::<Bls12_381>::setup(&mut test_rng(), 16);
        let initial_elements: Vec<ark_bls12_381::Fr> =
            (1u64..=3).map(ark_bls12_381::Fr::from).collect();
        for e in &initial_elements {
            acc.add_raw(e);
        }

        let non_member = ark_bls12_381::Fr::from(666u64);

        let proof = acc
            .non_mem_proof_create_raw(non_member)
            .expect("Non-membership proof creation failed");

        assert!(
            acc.non_mem_ver_raw(&proof, non_member),
            "initial should verify"
        );

        let (blinded_non_mem_proof, r) = acc.blind_non_mem_proof_raw(&proof, non_member);
        let acc_t = acc.value().clone();

        let sn_plus_one = ark_bls12_381::Fr::from(67u64);
        acc.add_raw(&sn_plus_one);

        let (pi_prime_t_prime, g2_sn_plus_one) =
            acc.blind_non_mem_proof_upd_raw(&blinded_non_mem_proof, &acc_t, &sn_plus_one);

        assert!(acc.ver_blind_non_mem_proof_upd_raw(
            &acc_t,
            &blinded_non_mem_proof,
            &pi_prime_t_prime,
            &g2_sn_plus_one,
        ));

        let updated_proof = acc.unblind_non_mem_proof_raw(
            &pi_prime_t_prime,
            &(r, blinded_non_mem_proof.1),
            non_member,
        );

        assert!(
            acc.non_mem_ver_raw(&updated_proof, non_member),
            "updated should verify"
        );
    }

    #[test]
    fn verifiers_reject_tampered_inputs() {
        use ark_bls12_381::Fr;
        use ark_std::test_rng;
        let mut acc = BilinearAccumulator::<Bls12_381>::setup(&mut test_rng(), 16);
        let elements: Vec<Fr> = (1u64..=4).map(Fr::from).collect();
        for e in &elements {
            acc.add_raw(e);
        }
        let g1 = acc.group.crs_g1[0];

        let mem = acc.mem_proof_create_raw(elements[2]).unwrap();
        assert!(!acc.mem_ver_raw(&mem, elements[1]));
        let bad_mem = MembershipProof {
            pi: (mem.pi.into_group() + g1).into_affine(),
        };
        assert!(!acc.mem_ver_raw(&bad_mem, elements[2]));

        let non_member = Fr::from(666u64);
        let non_mem = acc.non_mem_proof_create_raw(non_member).unwrap();
        assert!(!acc.non_mem_ver_raw(&non_mem, Fr::from(667u64)));
        let bad_non_mem = NonMembershipProof {
            y: non_mem.y + Fr::one(),
            b: non_mem.b,
        };
        assert!(!acc.non_mem_ver_raw(&bad_non_mem, non_member));

        let (blinded, _r) = acc.blind_non_mem_proof_raw(&non_mem, non_member);
        let acc_t = *acc.value();
        let sn_plus_one = Fr::from(67u64);
        acc.add_raw(&sn_plus_one);
        let ((q_prime, y), g2_sn) = acc.blind_non_mem_proof_upd_raw(&blinded, &acc_t, &sn_plus_one);
        assert!(acc.ver_blind_non_mem_proof_upd_raw(&acc_t, &blinded, &(q_prime, y), &g2_sn));
        let bad_q_prime = (q_prime.into_group() + g1).into_affine();
        assert!(!acc.ver_blind_non_mem_proof_upd_raw(&acc_t, &blinded, &(bad_q_prime, y), &g2_sn));
        let bad_g2_sn = (g2_sn.into_group() + acc.group.crs_g2[0]).into_affine();
        assert!(!acc.ver_blind_non_mem_proof_upd_raw(&acc_t, &blinded, &(q_prime, y), &bad_g2_sn));
    }

    #[test]
    fn add_batch_raw_matches_sequential_add() {
        use ark_bls12_381::Fr;
        use ark_std::test_rng;
        let elements: Vec<Fr> = (1u64..=20).map(Fr::from).collect();
        let mut seq = BilinearAccumulator::<Bls12_381>::setup(&mut test_rng(), 32);
        for e in &elements {
            seq.add_raw(e);
        }
        let mut batch = BilinearAccumulator::<Bls12_381>::setup(&mut test_rng(), 32);
        batch.add_raw(&elements[0]);
        let mut input = elements.clone();
        input.push(elements[3]);
        assert_eq!(batch.add_batch_raw(&input), elements.len() - 1);
        assert_eq!(batch.value(), seq.value());
        assert_eq!(batch.poly, seq.poly);
        assert_eq!(batch.add_batch_raw(&elements), 0);
        let proof = batch.mem_proof_create_raw(elements[7]).unwrap();
        assert!(batch.mem_ver_raw(&proof, elements[7]));
    }

    #[test]
    fn blind_mem_proof_from_shifts_matches_direct() {
        use ark_bls12_381::Fr;
        use ark_std::test_rng;
        let mut acc = BilinearAccumulator::<Bls12_381>::setup(&mut test_rng(), 32);
        let elements: Vec<Fr> = (1u64..=6).map(Fr::from).collect();
        acc.add_batch_raw(&elements);
        let member = elements[2];
        let (q, _) = BilinearAccumulator::<Bls12_381>::syn_div(&acc.poly, &member);
        let pi = acc.mem_proof_create_raw(member).unwrap().pi;
        let k = 5;
        let shifts = acc.shift_com(&acc.poly, k);

        let direct = acc.blind_mem_proof_raw(&mut test_rng(), &q, k).unwrap();
        let derived = BilinearAccumulator::<Bls12_381>::blind_mem_proof_from_shifts_raw(
            &mut test_rng(),
            &pi,
            &member,
            &shifts,
            k,
        )
        .unwrap();
        assert_eq!(derived, direct);
        assert!(
            BilinearAccumulator::<Bls12_381>::blind_mem_proof_from_shifts_raw(
                &mut test_rng(),
                &pi,
                &member,
                &shifts[..k - 1],
                k,
            )
            .is_none()
        );
    }
}

#[cfg(test)]
mod trait_tests {
    use super::*;
    use ark_bls12_381::{Bls12_381, Fr};
    use ark_std::test_rng;

    fn linear_factor(x: Fr) -> DensePolynomial<Fr> {
        DensePolynomial::from_coefficients_vec(vec![-x, Fr::one()])
    }

    fn product_poly(elements: &[Fr]) -> DensePolynomial<Fr> {
        elements.iter().fold(
            DensePolynomial::from_coefficients_vec(vec![Fr::one()]),
            |acc, x| &acc * &linear_factor(*x),
        )
    }

    #[test]
    fn trait_mem_proof_roundtrip() {
        let group = BilinearG1::<Bls12_381>::new(&mut test_rng(), 16);
        let mut acc = <BilinearAccumulator<Bls12_381> as Accumulator>::new(group);
        let elements: Vec<Fr> = (1u64..=4).map(Fr::from).collect();
        for e in &elements {
            <BilinearAccumulator<Bls12_381> as Accumulator>::add(&mut acc, e);
        }
        let proof =
            <BilinearAccumulator<Bls12_381> as Accumulator>::mem_proof_create(&acc, &elements[2])
                .expect("trait mem_proof_create");
        assert!(<BilinearAccumulator<Bls12_381> as Accumulator>::mem_ver(
            &acc,
            &proof,
            &elements[2]
        ));
    }

    #[test]
    fn trait_non_mem_proof_roundtrip() {
        let group = BilinearG1::<Bls12_381>::new(&mut test_rng(), 16);
        let mut acc = <BilinearAccumulator<Bls12_381> as Accumulator>::new(group);
        for e in (1u64..=4).map(Fr::from) {
            <BilinearAccumulator<Bls12_381> as Accumulator>::add(&mut acc, &e);
        }
        let non_member = Fr::from(666u64);
        let proof = <BilinearAccumulator<Bls12_381> as Accumulator>::non_mem_proof_create(
            &acc,
            &non_member,
        )
        .expect("trait non_mem_proof_create");
        assert!(
            <BilinearAccumulator<Bls12_381> as Accumulator>::non_mem_ver(&acc, &proof, &non_member)
        );
    }

    #[test]
    fn trait_blind_mem_proof_upd_roundtrip() {
        for group in [
            BilinearG1::<Bls12_381>::new(&mut test_rng(), 32),
            BilinearG1::<Bls12_381>::new_trapdoorless(&mut test_rng(), 32),
        ] {
            let mut acc = <BilinearAccumulator<Bls12_381> as Accumulator>::new(group);
            let initial: Vec<Fr> = (1u64..=3).map(Fr::from).collect();
            for e in &initial {
                <BilinearAccumulator<Bls12_381> as Accumulator>::add(&mut acc, e);
            }
            let element = initial[1];
            let proof =
                <BilinearAccumulator<Bls12_381> as Accumulator>::mem_proof_create(&acc, &element)
                    .expect("mem proof");

            let acc_t = *<BilinearAccumulator<Bls12_381> as Accumulator>::value(&acc);
            let (blinded, st) =
                <BilinearAccumulator<Bls12_381> as PrivatelyDelegatableAccumulator>::blind_mem_proof(
                    &acc, &proof,
                );

            let added: Vec<Fr> = (4u64..=5).map(Fr::from).collect();
            for e in &added {
                <BilinearAccumulator<Bls12_381> as Accumulator>::add(&mut acc, e);
            }
            let delta = added.clone();

            let (upd, aux, _new_acc) =
                <BilinearAccumulator<Bls12_381> as PrivatelyDelegatableAccumulator>::blind_mem_proof_upd(
                    &acc, &acc_t, &blinded, &delta,
                )
                .expect("upd");
            assert_eq!(
                matches!(aux, MembershipUpdateAux::Dleq(_)),
                acc.group.tau().is_some()
            );
            assert!(<BilinearAccumulator<Bls12_381> as PrivatelyDelegatableAccumulator>::ver_blind_mem_proof_upd(
                &acc, &acc_t, &blinded, &upd, &aux,
            ));

            let unblinded =
                <BilinearAccumulator<Bls12_381> as PrivatelyDelegatableAccumulator>::unblind_mem_proof(
                    &acc,
                    &BlindedMembershipBundle {
                        pi_blinded: upd.pi_prime,
                        crs_prime: blinded.crs_prime.clone(),
                        poly_s: blinded.poly_s.clone(),
                    },
                    &st,
                );
            assert!(<BilinearAccumulator<Bls12_381> as Accumulator>::mem_ver(
                &acc, &unblinded, &element,
            ));
        }
    }

    #[test]
    fn trait_blind_non_mem_proof_upd_roundtrip() {
        let group = BilinearG1::<Bls12_381>::new(&mut test_rng(), 16);
        let mut acc = <BilinearAccumulator<Bls12_381> as Accumulator>::new(group);
        for e in (1u64..=3).map(Fr::from) {
            <BilinearAccumulator<Bls12_381> as Accumulator>::add(&mut acc, &e);
        }
        let non_member = Fr::from(666u64);
        let blinded =
            <BilinearAccumulator<Bls12_381> as PrivatelyDelegatableAccumulator>::blind_non_mem_proof(
                &acc, &non_member,
            );

        let added = Fr::from(67u64);
        <BilinearAccumulator<Bls12_381> as Accumulator>::add(&mut acc, &added);
        let delta = vec![added];

        let upd =
            <BilinearAccumulator<Bls12_381> as PrivatelyDelegatableAccumulator>::blind_non_mem_proof_upd(
                &acc, &blinded, &delta,
            )
            .expect("non-mem upd");
        let acc_t_prime = *<BilinearAccumulator<Bls12_381> as Accumulator>::value(&acc);
        assert!(<BilinearAccumulator<Bls12_381> as PrivatelyDelegatableAccumulator>::ver_blind_non_mem_proof_upd(
            &acc, &acc_t_prime, &blinded, &upd,
        ));

        let unblinded =
            <BilinearAccumulator<Bls12_381> as PrivatelyDelegatableAccumulator>::unblind_non_mem_proof(
                &acc, &blinded.r, &upd,
            );
        assert!(
            <BilinearAccumulator<Bls12_381> as Accumulator>::non_mem_ver(
                &acc,
                &unblinded,
                &non_member,
            )
        );
    }
}
