use crate::traits::Group;
#[cfg(feature = "bilinear")]
use ark_ec::{pairing::Pairing, AffineRepr, CurveGroup};
#[cfg(feature = "bilinear")]
use ark_ff::{One, PrimeField, UniformRand, Zero};
#[cfg(feature = "bilinear")]
use ark_poly::{univariate::DensePolynomial, DenseUVPolynomial};
#[cfg(feature = "bilinear")]
use ark_poly_commit::kzg10::{Powers, KZG10};
#[cfg(feature = "bilinear")]
use rand::Rng;
#[cfg(feature = "bilinear")]
use sha2::{Digest, Sha256};

type Proof<G> = (
    <G as Group>::Element,
    <G as Group>::Element,
    <G as Group>::Exponent,
);

#[derive(Debug, Clone)]
pub struct NIZK<'a, G: Group> {
    group: &'a G,
}

impl<'a, G: Group> NIZK<'a, G> {
    pub fn setup(group: &'a G) -> NIZK<'a, G> {
        NIZK { group }
    }

    fn challenge(
        &self,
        g: &G::Element,
        u: &G::Element,
        h: &G::Element,
        v: &G::Element,
        a: &G::Element,
    ) -> G::Exponent {
        const DST: &[u8] = b"PADP-v1/dleq/fs-challenge";

        let parts = [
            self.group.element_to_bytes(g),
            self.group.element_to_bytes(u),
            self.group.element_to_bytes(h),
            self.group.element_to_bytes(v),
            self.group.element_to_bytes(a),
        ];

        let mut transcript =
            Vec::with_capacity(DST.len() + parts.iter().map(|p| 8 + p.len()).sum::<usize>());
        transcript.extend_from_slice(DST);
        for part in &parts {
            transcript.extend_from_slice(&(part.len() as u64).to_le_bytes());
            transcript.extend_from_slice(part);
        }

        self.group.hash_to_prime(&transcript)
    }

    pub fn dleq_challenge(
        &self,
        g: &G::Element,
        u: &G::Element,
        h: &G::Element,
        v: &G::Element,
        a: &G::Element,
    ) -> G::Exponent {
        self.challenge(g, u, h, v, a)
    }

    pub fn prove_dleq(
        &self,
        g: &G::Element,
        u: &G::Element,
        h: &G::Element,
        v: &G::Element,
        w: &G::Exponent,
    ) -> (G::Element, G::Element, G::Element, G::Element, G::Exponent) {
        let a = self.group.exp_with_trapdoor(&self.group.g(), w);
        self.prove_dleq_with_commitment(g, u, h, v, w, a)
    }

    pub fn prove_dleq_with_commitment(
        &self,
        g: &G::Element,
        u: &G::Element,
        h: &G::Element,
        v: &G::Element,
        w: &G::Exponent,
        a: G::Element,
    ) -> (G::Element, G::Element, G::Element, G::Element, G::Exponent) {
        let e = self.challenge(g, u, h, v, &a);
        let (q, r) = G::exp_div_rem(w, &e);

        let gen = self.group.g();
        let Q1 = self.group.exp_with_trapdoor(g, &q);
        let Q2 = self.group.exp_with_trapdoor(h, &q);
        let Q3 = if *g == gen {
            Q1.clone()
        } else if *h == gen {
            Q2.clone()
        } else {
            self.group.exp_with_trapdoor(&gen, &q)
        };

        (Q1, Q2, Q3, a, r)
    }

    pub fn verify_dleq(
        &self,
        g: &G::Element,
        u: &G::Element,
        h: &G::Element,
        v: &G::Element,
        proof: &(G::Element, G::Element, G::Element, G::Element, G::Exponent),
    ) -> bool {
        let q1 = &proof.0;
        let q2 = &proof.1;
        let q3 = &proof.2;
        let a = &proof.3;
        let r = &proof.4;

        let e = self.challenge(g, u, h, v, a);

        let lhs_1 = self
            .group
            .mul(&self.group.exp(g, r), &self.group.exp(q1, &e));
        let lhs_2 = self
            .group
            .mul(&self.group.exp(h, r), &self.group.exp(q2, &e));
        let lhs_3 = self
            .group
            .mul(&self.group.exp(&self.group.g(), r), &self.group.exp(q3, &e));

        lhs_1 == *u && lhs_2 == *v && lhs_3 == *a
    }
}

#[cfg(feature = "bilinear")]
#[derive(Clone, Debug, PartialEq)]
pub struct PoeStarProof<E: Pairing> {
    pub q: E::G1Affine,
}

#[cfg(feature = "bilinear")]
#[derive(Clone, Debug, PartialEq)]
pub struct PoeEqAndProof<E: Pairing> {
    pub left: PoeStarProof<E>,
    pub right: PoeStarProof<E>,
    pub beta: E::ScalarField,
}

#[cfg(feature = "bilinear")]
pub struct BilinearNIZK;

#[cfg(feature = "bilinear")]
impl BilinearNIZK {
    const FS_DST: &'static [u8] = b"PADP-v1/poe-eq-sigma-g1/fs-challenge";
    const DLEQ_DST: &'static [u8] = b"PADP-v1/dleq-g1/fs-challenge";

    fn fs<E: Pairing>(
        g: &E::G1Affine,
        u: &E::G1Affine,
        h: &E::G1Affine,
        v: &E::G1Affine,
        poly: &DensePolynomial<E::ScalarField>,
    ) -> E::ScalarField
    where
        E::ScalarField: PrimeField,
    {
        use ark_serialize::CanonicalSerialize;

        fn absorb<T: CanonicalSerialize>(hasher: &mut Sha256, item: &T) {
            let mut buf = Vec::with_capacity(item.compressed_size());
            item.serialize_compressed(&mut buf)
                .expect("infallible: serializing into Vec");
            hasher.update((buf.len() as u64).to_le_bytes());
            hasher.update(&buf);
        }

        let mut hasher = Sha256::new();
        hasher.update(Self::FS_DST);
        absorb(&mut hasher, g);
        absorb(&mut hasher, u);
        absorb(&mut hasher, h);
        absorb(&mut hasher, v);
        absorb(&mut hasher, poly);

        let digest = hasher.finalize();
        let mut alpha = E::ScalarField::from_le_bytes_mod_order(&digest);
        if alpha.is_zero() {
            alpha = E::ScalarField::one();
        }
        alpha
    }

    pub fn poe_eq_challenge<E: Pairing>(
        g: &E::G1Affine,
        u: &E::G1Affine,
        h: &E::G1Affine,
        v: &E::G1Affine,
        poly: &DensePolynomial<E::ScalarField>,
    ) -> E::ScalarField
    where
        E::ScalarField: PrimeField,
    {
        Self::fs::<E>(g, u, h, v, poly)
    }

    fn syn_div_by_x_minus_c<E: Pairing>(
        poly: &DensePolynomial<E::ScalarField>,
        c: &E::ScalarField,
    ) -> (DensePolynomial<E::ScalarField>, E::ScalarField) {
        let coeffs = poly.coeffs();
        if coeffs.len() <= 1 {
            let r = coeffs.first().copied().unwrap_or_else(E::ScalarField::zero);
            return (DensePolynomial::zero(), r);
        }

        let n = coeffs.len();
        let mut q = vec![E::ScalarField::zero(); n - 1];
        q[n - 2] = coeffs[n - 1];
        for i in (0..n - 2).rev() {
            q[i] = coeffs[i + 1] + *c * q[i + 1];
        }

        let r = coeffs[0] + *c * q[0];
        (DensePolynomial::from_coefficients_vec(q), r)
    }

    fn syn_div_by_x_plus_alpha<E: Pairing>(
        poly: &DensePolynomial<E::ScalarField>,
        alpha: &E::ScalarField,
    ) -> (DensePolynomial<E::ScalarField>, E::ScalarField) {
        let c = -*alpha;
        Self::syn_div_by_x_minus_c::<E>(poly, &c)
    }

    pub fn com<E: Pairing>(
        powers: &Powers<E>,
        poly: &DensePolynomial<E::ScalarField>,
    ) -> Option<E::G1Affine> {
        let (commitment, _) =
            KZG10::<E, DensePolynomial<E::ScalarField>>::commit(powers, poly, None, None).ok()?;
        Some(commitment.0)
    }

    pub fn prove_poe_eq<E: Pairing>(
        powers_for_g: &Powers<E>,
        powers_for_h: &Powers<E>,
        powers_for_g1: &Powers<E>,
        g: &E::G1Affine,
        u: &E::G1Affine,
        h: &E::G1Affine,
        v: &E::G1Affine,
        poly: &DensePolynomial<E::ScalarField>,
    ) -> Option<(
        E::G1Affine,
        E::G1Affine,
        E::G1Affine,
        E::ScalarField,
        E::G1Affine,
    )>
    where
        E::ScalarField: PrimeField,
    {
        if powers_for_g.powers_of_g.first() != Some(g)
            || powers_for_h.powers_of_g.first() != Some(h)
        {
            return None;
        }

        let alpha = Self::fs::<E>(g, u, h, v, poly);
        let (h_poly, beta) = Self::syn_div_by_x_plus_alpha::<E>(poly, &alpha);

        let qg = Self::com::<E>(powers_for_g, &h_poly)?;
        let qh = Self::com::<E>(powers_for_h, &h_poly)?;
        let gwidehat = Self::com::<E>(powers_for_g1, &h_poly)?;
        let gwidetilde = Self::com::<E>(powers_for_g1, poly)?;

        Some((qg, qh, gwidehat, beta, gwidetilde))
    }

    pub fn verify_poe_eq<E: Pairing>(
        g1: &E::G1Affine,
        g: &E::G1Affine,
        u: &E::G1Affine,
        h: &E::G1Affine,
        v: &E::G1Affine,
        g2: &E::G2Affine,
        g2_s: &E::G2Affine,
        poly: &DensePolynomial<E::ScalarField>,
        proof: &(
            E::G1Affine,
            E::G1Affine,
            E::G1Affine,
            E::ScalarField,
            E::G1Affine,
        ),
    ) -> bool
    where
        E::ScalarField: PrimeField,
    {
        let alpha = Self::fs::<E>(g, u, h, v, poly);
        let beta = proof.3;

        let g2_s_plus_alpha = (g2_s.into_group() + g2.into_group() * alpha).into_affine();

        let mut rng = rand::thread_rng();
        let rho2 = E::ScalarField::from(rng.gen::<u128>());
        let rho3 = E::ScalarField::from(rng.gen::<u128>());

        let q = proof.0.into_group() + proof.1 * rho2 + proof.2 * rho3;
        let rest = (g.into_group() + *h * rho2 + *g1 * rho3) * beta
            - (u.into_group() + *v * rho2 + proof.4 * rho3);

        E::multi_pairing(
            [q.into_affine(), rest.into_affine()],
            [g2_s_plus_alpha, *g2],
        )
        .is_zero()
    }

    pub fn dleq_challenge<E: Pairing>(
        g: &E::G1Affine,
        u: &E::G1Affine,
        h: &E::G1Affine,
        v: &E::G1Affine,
        a: &E::G1Affine,
        b: &E::G1Affine,
    ) -> E::ScalarField {
        use ark_serialize::CanonicalSerialize;

        let mut hasher = Sha256::new();
        hasher.update(Self::DLEQ_DST);
        for p in [g, u, h, v, a, b] {
            let mut buf = Vec::with_capacity(p.compressed_size());
            p.serialize_compressed(&mut buf)
                .expect("infallible: serializing into Vec");
            hasher.update((buf.len() as u64).to_le_bytes());
            hasher.update(&buf);
        }
        E::ScalarField::from_le_bytes_mod_order(&hasher.finalize())
    }

    pub fn prove_dleq<E: Pairing>(
        g: &E::G1Affine,
        u: &E::G1Affine,
        h: &E::G1Affine,
        v: &E::G1Affine,
        w: &E::ScalarField,
    ) -> (E::ScalarField, E::ScalarField) {
        let k = E::ScalarField::rand(&mut rand::thread_rng());
        let ab = E::G1::normalize_batch(&[*g * k, *h * k]);
        let c = Self::dleq_challenge::<E>(g, u, h, v, &ab[0], &ab[1]);
        (c, k + c * w)
    }

    pub fn verify_dleq<E: Pairing>(
        g: &E::G1Affine,
        u: &E::G1Affine,
        h: &E::G1Affine,
        v: &E::G1Affine,
        proof: &(E::ScalarField, E::ScalarField),
    ) -> bool {
        let (c, z) = *proof;
        let ab = E::G1::normalize_batch(&[*g * z - *u * c, *h * z - *v * c]);
        Self::dleq_challenge::<E>(g, u, h, v, &ab[0], &ab[1]) == c
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::groups::rsa_group::RsaGroup;
    use crate::traits::Group;
    use num_bigint::BigUint;

    #[test]
    pub fn test_dleq() {
        let pp = BigUint::from(12345u32);
        let group = RsaGroup::new(pp.clone(), pp.clone(), Some(pp));

        let nizk = NIZK::setup(&group);
        let g = BigUint::from(2u32);
        let h = BigUint::from(3u32);

        let w = BigUint::from(42u32);
        let u = group.exp(&g, &w);
        let v = group.exp(&h, &w);

        let proof = nizk.prove_dleq(&g, &u, &h, &v, &w);

        assert!(nizk.verify_dleq(&g, &u, &h, &v, &proof));
    }

    #[test]
    pub fn test_dleq_wrong() {
        let pp = BigUint::from(12345u32);
        let group = RsaGroup::new(pp.clone(), pp.clone(), Some(pp));
        let nizk = NIZK::setup(&group);

        let g = BigUint::from(2u32);
        let h = BigUint::from(3u32);

        let w = BigUint::from(42u32);
        let u = group.exp(&g, &w);
        let v = group.exp(&h, &w);

        let proof = nizk.prove_dleq(&g, &u, &h, &v, &w);

        let invalid_proof = (proof.0, proof.1, proof.2, proof.3, BigUint::from(43u32));

        assert!(!nizk.verify_dleq(&g, &u, &h, &v, &invalid_proof));
    }

    #[cfg(feature = "class-group")]
    #[test]
    pub fn test_dleq_class_group() {
        use crate::groups::class_group::{ClassGroup, ClassGroupExponent};
        let group = ClassGroup::setup();
        let nizk = NIZK::setup(&group);

        let g = group.g();
        let h = group.g();

        let w = ClassGroupExponent(curv::BigInt::from(42));
        let u = group.exp(&g, &w);
        let v = group.exp(&h, &w);

        let proof = nizk.prove_dleq(&g, &u, &h, &v, &w);

        assert!(nizk.verify_dleq(&g, &u, &h, &v, &proof));
    }
}

#[cfg(all(test, feature = "bilinear"))]
mod bilinear_poe_tests {
    use super::*;
    use ark_bls12_381::{Bls12_381, Fr};
    use ark_ec::{pairing::Pairing, AffineRepr, CurveGroup};
    use ark_poly_commit::kzg10::Powers;
    use std::borrow::Cow;

    fn build_powers(
        degree: usize,
    ) -> (
        Powers<'static, Bls12_381>,
        <Bls12_381 as Pairing>::G2Affine,
        <Bls12_381 as Pairing>::G2Affine,
    ) {
        let mut rng = ark_std::test_rng();
        let pp = KZG10::<Bls12_381, DensePolynomial<Fr>>::setup(degree + 1, false, &mut rng)
            .expect("KZG setup failed");

        let powers_of_g: Vec<<Bls12_381 as Pairing>::G1Affine> =
            pp.powers_of_g.iter().take(degree + 1).copied().collect();

        let powers = Powers {
            powers_of_g: Cow::Owned(powers_of_g),
            powers_of_gamma_g: Cow::Borrowed(&[]),
        };

        (powers, pp.h, pp.beta_h)
    }

    fn scale_powers_for_base(
        base_powers: &Powers<'static, Bls12_381>,
        base_scalar: Fr,
    ) -> Powers<'static, Bls12_381> {
        let scaled_powers_of_g: Vec<<Bls12_381 as Pairing>::G1Affine> = base_powers
            .powers_of_g
            .iter()
            .map(|g_pow| (g_pow.into_group() * base_scalar).into_affine())
            .collect();

        Powers {
            powers_of_g: Cow::Owned(scaled_powers_of_g),
            powers_of_gamma_g: Cow::Borrowed(&[]),
        }
    }

    #[test]
    fn poe_eq_and_sigma_verifies_valid_proof() {
        let degree = 8;

        let (powers_g1, g2, g2_s) = build_powers(degree);
        let powers_g = scale_powers_for_base(&powers_g1, Fr::from(7u64));
        let powers_h = scale_powers_for_base(&powers_g1, Fr::from(13u64));

        let g = powers_g
            .powers_of_g
            .first()
            .copied()
            .expect("CRS must include base element");
        let h = powers_h
            .powers_of_g
            .first()
            .copied()
            .expect("CRS must include base element");

        let poly = DensePolynomial::from_coefficients_vec(vec![
            Fr::from(5u64),
            Fr::from(3u64),
            Fr::from(11u64),
        ]);

        let u = BilinearNIZK::com::<Bls12_381>(&powers_g, &poly)
            .expect("CRS length must cover polynomial degree");
        let v = BilinearNIZK::com::<Bls12_381>(&powers_h, &poly)
            .expect("CRS length must cover polynomial degree");

        let proof = BilinearNIZK::prove_poe_eq::<Bls12_381>(
            &powers_g, &powers_h, &powers_g1, &g, &u, &h, &v, &poly,
        )
        .expect("CRS vectors must be consistent and long enough");

        assert!(BilinearNIZK::verify_poe_eq::<Bls12_381>(
            &powers_g1.powers_of_g[0],
            &g,
            &u,
            &h,
            &v,
            &g2,
            &g2_s,
            &poly,
            &proof,
        ));
    }

    #[test]
    fn poe_eq_and_sigma_rejects_tampered_component() {
        let degree = 8;

        let (powers_g1, g2, g2_s) = build_powers(degree);
        let powers_g = scale_powers_for_base(&powers_g1, Fr::from(7u64));
        let powers_h = scale_powers_for_base(&powers_g1, Fr::from(13u64));

        let g = powers_g
            .powers_of_g
            .first()
            .copied()
            .expect("CRS must include base element");
        let h = powers_h
            .powers_of_g
            .first()
            .copied()
            .expect("CRS must include base element");

        let poly = DensePolynomial::from_coefficients_vec(vec![
            Fr::from(5u64),
            Fr::from(3u64),
            Fr::from(11u64),
        ]);

        let u = BilinearNIZK::com::<Bls12_381>(&powers_g, &poly)
            .expect("CRS length must cover polynomial degree");
        let v = BilinearNIZK::com::<Bls12_381>(&powers_h, &poly)
            .expect("CRS length must cover polynomial degree");

        let proof = BilinearNIZK::prove_poe_eq::<Bls12_381>(
            &powers_g, &powers_h, &powers_g1, &g, &u, &h, &v, &poly,
        )
        .expect("CRS vectors must be consistent and long enough");

        let bad_q_v = (proof.1.into_group() + g.into_group()).into_affine();
        let bad_proof = (proof.0, bad_q_v, proof.2, proof.3, proof.4);

        assert!(!BilinearNIZK::verify_poe_eq::<Bls12_381>(
            &powers_g1.powers_of_g[0],
            &g,
            &u,
            &h,
            &v,
            &g2,
            &g2_s,
            &poly,
            &bad_proof,
        ));
    }

    #[test]
    fn poe_eq_and_sigma_rejects_wrong_statement() {
        let degree = 8;

        let (powers_g1, g2, g2_s) = build_powers(degree);
        let powers_g = scale_powers_for_base(&powers_g1, Fr::from(7u64));
        let powers_h = scale_powers_for_base(&powers_g1, Fr::from(13u64));

        let g = powers_g
            .powers_of_g
            .first()
            .copied()
            .expect("CRS must include base element");
        let h = powers_h
            .powers_of_g
            .first()
            .copied()
            .expect("CRS must include base element");

        let poly = DensePolynomial::from_coefficients_vec(vec![
            Fr::from(5u64),
            Fr::from(3u64),
            Fr::from(11u64),
        ]);
        let wrong_poly = DensePolynomial::from_coefficients_vec(vec![
            Fr::from(5u64),
            Fr::from(9u64),
            Fr::from(11u64),
        ]);

        let u = BilinearNIZK::com::<Bls12_381>(&powers_g, &poly)
            .expect("CRS length must cover polynomial degree");
        let v = BilinearNIZK::com::<Bls12_381>(&powers_h, &poly)
            .expect("CRS length must cover polynomial degree");

        let proof = BilinearNIZK::prove_poe_eq::<Bls12_381>(
            &powers_g, &powers_h, &powers_g1, &g, &u, &h, &v, &poly,
        )
        .expect("CRS vectors must be consistent and long enough");

        assert!(!BilinearNIZK::verify_poe_eq::<Bls12_381>(
            &powers_g1.powers_of_g[0],
            &g,
            &u,
            &h,
            &v,
            &g2,
            &g2_s,
            &wrong_poly,
            &proof,
        ));
    }

    #[test]
    fn poe_eq_batched_rejects_each_tampered_component() {
        let (powers_g1, g2, g2_s) = build_powers(8);
        let powers_g = scale_powers_for_base(&powers_g1, Fr::from(7u64));
        let powers_h = scale_powers_for_base(&powers_g1, Fr::from(13u64));
        let g = powers_g.powers_of_g[0];
        let h = powers_h.powers_of_g[0];
        let poly = DensePolynomial::from_coefficients_vec(vec![
            Fr::from(5u64),
            Fr::from(3u64),
            Fr::from(11u64),
        ]);
        let u = BilinearNIZK::com::<Bls12_381>(&powers_g, &poly).unwrap();
        let v = BilinearNIZK::com::<Bls12_381>(&powers_h, &poly).unwrap();
        let proof = BilinearNIZK::prove_poe_eq::<Bls12_381>(
            &powers_g, &powers_h, &powers_g1, &g, &u, &h, &v, &poly,
        )
        .unwrap();
        let verify = |p: &(_, _, _, Fr, _)| {
            BilinearNIZK::verify_poe_eq::<Bls12_381>(
                &powers_g1.powers_of_g[0],
                &g,
                &u,
                &h,
                &v,
                &g2,
                &g2_s,
                &poly,
                p,
            )
        };
        assert!(verify(&proof));

        let bump =
            |p: <Bls12_381 as Pairing>::G1Affine| (p.into_group() + g.into_group()).into_affine();
        assert!(!verify(&(
            bump(proof.0),
            proof.1,
            proof.2,
            proof.3,
            proof.4
        )));
        assert!(!verify(&(
            proof.0,
            bump(proof.1),
            proof.2,
            proof.3,
            proof.4
        )));
        assert!(!verify(&(
            proof.0,
            proof.1,
            bump(proof.2),
            proof.3,
            proof.4
        )));
        assert!(!verify(&(
            proof.0,
            proof.1,
            proof.2,
            proof.3 + Fr::from(1u64),
            proof.4
        )));
        assert!(!verify(&(
            proof.0,
            proof.1,
            proof.2,
            proof.3,
            bump(proof.4)
        )));
    }

    #[test]
    fn dleq_g1_verifies_and_rejects_tampering() {
        let (powers, _, _) = build_powers(2);
        let g = powers.powers_of_g[1];
        let h = powers.powers_of_g[2];
        let w = Fr::from(1234567u64);
        let u = (g * w).into_affine();
        let v = (h * w).into_affine();
        let (c, z) = BilinearNIZK::prove_dleq::<Bls12_381>(&g, &u, &h, &v, &w);
        let verify =
            |u: &_, v: &_, proof: &_| BilinearNIZK::verify_dleq::<Bls12_381>(&g, u, &h, v, proof);
        assert!(verify(&u, &v, &(c, z)));
        assert!(!verify(&u, &v, &(c + Fr::from(1u64), z)));
        assert!(!verify(&u, &v, &(c, z + Fr::from(1u64))));
        assert!(!verify(&v, &u, &(c, z)));

        let v_bad = (h * (w + Fr::from(1u64))).into_affine();
        let bad = BilinearNIZK::prove_dleq::<Bls12_381>(&g, &u, &h, &v_bad, &w);
        assert!(!verify(&u, &v_bad, &bad));
    }
}
