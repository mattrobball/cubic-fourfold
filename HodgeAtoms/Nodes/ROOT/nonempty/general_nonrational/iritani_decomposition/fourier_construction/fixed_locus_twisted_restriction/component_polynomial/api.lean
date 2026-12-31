module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import Mathlib.Algebra.Polynomial.Eval.Coeff

public section
open AlgebraicGeometry CategoryTheory AlgebraicTopology.Singular
open scoped TensorProduct
namespace HodgeAtoms
local notation "Laur" => LaurentPolynomial ℂ

theorem bigJFixed_component_covector (M : TopCat.{0}) (v : ℕ)
    (z : Laur ⊗[ℚ] (Homology ℚ M v : Type)) :
    ∃ J : OrdinaryCohomologyRing M ℂ →ₗ[ℂ] Laur,
      ∀ a : OrdinaryCohomologyRing M ℂ, J a =
        let c := mixedKroneckerPairing ℂ M v (a v)
        let h := ((algebraMap ℂ Laur).toAddMonoidHom.toRatLinearMap).comp c
        TensorProduct.lift ((LinearMap.mul ℚ Laur).compl₂ h) z := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0,fun _ => by simp⟩
  | add x y hx hy =>
    obtain ⟨J,hJ⟩ := hx
    obtain ⟨K,hK⟩ := hy
    exact ⟨J+K,fun a => by rw [LinearMap.add_apply, hJ, hK]; simp only [map_add]⟩
  | tmul c w =>
    let f (a : OrdinaryCohomologyRing M ℂ) := mixedKroneckerPairing ℂ M v (a v) w
    have ha (a b : OrdinaryCohomologyRing M ℂ) : f (a+b) = f a + f b := by
      simp [f]
    have hs (s : ℂ) (a : OrdinaryCohomologyRing M ℂ) : f (s • a) = s • f a := by
      change mixedKroneckerPairing ℂ M v (s • a v) w = _
      rw [map_smul]; rfl
    let J : OrdinaryCohomologyRing M ℂ →ₗ[ℂ] ℂ := ⟨⟨f,ha⟩,hs⟩
    refine ⟨(LinearMap.mulLeft ℂ c).comp ((Algebra.linearMap ℂ Laur).comp J),fun a => ?_⟩
    rw [TensorProduct.lift.tmul]
    rfl

theorem bigJFixed_component_extend {A : Type*} [Semiring A] [Algebra ℂ A]
    (J : A →ₗ[ℂ] Laur) :
    let f := fun p : Polynomial A => ∑ l ∈ p.support, LaurentPolynomial.T (l : ℤ) * J (p.coeff l)
    (∀ p q, f (p+q) = f p + f q) ∧
    (∀ (c : Polynomial ℂ) p, f (c.map (algebraMap ℂ A) * p) = c.toLaurent * f p) := by
  intro f
  have hadd (p q) : f (p+q) = f p + f q := by
    exact Polynomial.sum_add_index p q (fun l a => LaurentPolynomial.T (l : ℤ) * J a)
      (fun _ => by simp) (fun _ _ _ => by rw [map_add,mul_add])
  have hm (n : ℕ) (a : A) : f (Polynomial.monomial n a) = LaurentPolynomial.T (n : ℤ) * J a :=
    Polynomial.sum_monomial_index a (fun l a => LaurentPolynomial.T (l : ℤ) * J a) (by simp)
  refine ⟨hadd, fun c p => ?_⟩
  induction c using Polynomial.induction_on' with
  | add c d hc hd => rw [Polynomial.map_add, add_mul, hadd, hc, hd, map_add, add_mul]
  | monomial m c =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [mul_add, hadd, hp, hq, hadd, mul_add]
    | monomial n a =>
      rw [Polynomial.map_monomial, Polynomial.monomial_mul_monomial, hm, hm,
        ← Algebra.smul_def, map_smul, Algebra.smul_def, ← Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.toLaurent_C_mul_X_pow, Nat.cast_add, LaurentPolynomial.T_add,
        show algebraMap ℂ Laur = LaurentPolynomial.C from rfl]
      ac_rfl

theorem bigJFixed_component_polynomial (M : TopCat.{0})
    (z : DirectSum ℕ (fun v => Laur ⊗[ℚ] (Homology ℚ M v : Type))) :
    let f := bigJFixed_componentScalar M z
    (∀ p q, f (p+q) = f p + f q) ∧
    (∀ (c : Polynomial ℂ) p,
      f (c.map (algebraMap ℂ (OrdinaryCohomologyRing M ℂ)) * p) = c.toLaurent * f p) := by
  classical
  choose J hJ using fun v => bigJFixed_component_covector M v (z v)
  let g (v : ℕ) (p : Polynomial (OrdinaryCohomologyRing M ℂ)) :=
    ∑ l ∈ p.support, LaurentPolynomial.T (l : ℤ) * J v (p.coeff l)
  have hf (p) : bigJFixed_componentScalar M z p = ∑ v ∈ z.support, g v p := by
    simp only [bigJFixed_componentScalar,g,hJ]
  constructor
  · intro p q
    rw [hf,hf,hf,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => (bigJFixed_component_extend (J v)).1 p q
  · intro c p
    rw [hf,hf,Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => (bigJFixed_component_extend (J v)).2 c p

end HodgeAtoms
