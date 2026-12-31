module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_contract
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.support_trace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.euler_inverse
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public section
open AlgebraicGeometry CategoryTheory AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open scoped TensorProduct
namespace HodgeAtoms
open QRR LaurentPolynomial
local notation "Laur" => LaurentPolynomial ℂ
local notation "Λ" => Polynomial ℂ

/-- A Laurent polynomial whose coefficients are the values of an additive map on the coefficients
of a polynomial has at one the value of the map on the polynomial at one. -/
@[blueprint "HodgeAtoms.laurent_eval_one_of_coeff"]
theorem laurent_eval_one_of_coeff {H : Type*} [Ring H] (φ : H →+ ℂ) (q : Polynomial H)
    (f : Laur) (h : ∀ l : ℤ, f.coeff l = φ (q.toLaurent.coeff l)) :
    eval₂ (RingHom.id ℂ) 1 f = φ (q.eval 1) := by
  have hf : f = ∑ n ∈ q.support, C (φ (q.coeff n)) * T (n : ℤ) := by
    apply LaurentPolynomial.ext
    intro l
    rw [h l]
    conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow q]
    simp only [map_sum, Polynomial.toLaurent_C_mul_X_pow, AddMonoidAlgebra.coeff_sum,
      Finsupp.coe_finsetSum, Finset.sum_apply, coeff_C_mul_T]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs
    · rfl
    · exact map_zero φ
  rw [hf, map_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [eval₂_C_mul_T_n]
  simp

/-- If a localized class integrates multiples of the Euler class of a bundle without weight zero as
ordinary integration does, then its integral of any class at one is the ordinary integral of the
quotient by the Euler class at one. -/
@[blueprint "HodgeAtoms.fixedFamily_value"]
theorem fixedFamily_value (F : SmoothProjectiveComplexVariety) {W : Finset ℤ}
    (hw : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    [MulAction ℂˣ (ComplexPoint F.over)] [ContinuousSMul ℂˣ (ComplexPoint F.over)]
    (tf : ∀ (t : ℂˣ) (v : ComplexPoint F.over), t • v = v)
    (A : TopCat.{0}) [MulAction ℂˣ A] [ContinuousSMul ℂˣ A]
    (ta : ∀ (t : ℂˣ) (v : A), t • v = v)
    (r : C(A,ComplexPoint F.over)) (hr : ∀ (t : ℂˣ) (v : A), r (t • v) = t • r v)
    (z : DirectSum ℕ (fun v => Laur ⊗[ℚ] (Homology ℚ A v : Type))) :
    let E := borelTrivialActionPolynomialEquiv (ComplexPoint F.over) tf
    let L := fun p => bigJFixed_componentScalar A z ((borelTrivialActionPolynomialEquiv A ta).symm
      (borelCohomologyRingPullback (R := ℂ) r hr (E p)))
    ∀ e : Polynomial (CohomologyRing F),
      e.toLaurent = gradedBundleEquivariantEulerClass F W V →
      (∀ (q : Polynomial (CohomologyRing F)) (k : ℤ),
        (L (q * e)).coeff k = cohomologyForm F (q.toLaurent.coeff k)) →
      ∀ (p : Polynomial (CohomologyRing F)) (u : CohomologyRing F),
        u * e.eval 1 = p.eval 1 →
        eval₂ (RingHom.id ℂ) 1 (L p) = cohomologyForm F u := by
  intro E L e he hcap p u hu
  obtain ⟨_,_,inv,hi,_⟩ := bigJFixed_euler_inverse F hw V
  let σ : Polynomial (CohomologyRing F) →+* CohomologyRing F :=
    Polynomial.eval₂RingHom' (RingHom.id _) 1 (fun a => Commute.one_right _)
  have hσ (x : Polynomial (CohomologyRing F)) : σ x = x.eval 1 := rfl
  have hX (m : ℕ) : σ (Polynomial.X ^ m) = 1 := by
    rw [map_pow, hσ, Polynomial.eval_X, one_pow]
  have hclear (y : Polynomial (CohomologyRing F)) :
      ∃ (n : ℕ) (q : Polynomial (CohomologyRing F)), q * e = y * Polynomial.X ^ n := by
    obtain ⟨n,q,hq⟩ := exists_T_pow (y.toLaurent * inv)
    refine ⟨n,q,Polynomial.toLaurent_injective ?_⟩
    rw [map_mul, hq, he, map_mul, Polynomial.toLaurent_X_pow, mul_assoc, mul_assoc y.toLaurent,
      T_mul, ← mul_assoc inv, hi, one_mul]
  obtain ⟨n,q,hq⟩ := hclear p
  obtain ⟨m,v,hv⟩ := hclear 1
  have hvs : σ v * σ e = 1 := by rw [← map_mul, hv, one_mul, hX]
  have hcomm : σ e * σ v = σ v * σ e := by
    rw [← map_mul, ← map_mul]
    congr 1
    apply Polynomial.toLaurent_injective
    rw [map_mul, map_mul, he]
    exact bigJFixed_euler_central F hw V _
  have hqs : σ q = u := by
    have h : σ q * σ e = u * σ e := by
      rw [← map_mul, hq, map_mul, hX, mul_one]
      exact hu.symm
    calc σ q = σ q * (σ e * σ v) := by rw [hcomm, hvs, mul_one]
      _ = u * (σ e * σ v) := by rw [← mul_assoc, h, mul_assoc]
      _ = u := by rw [hcomm, hvs, mul_one]
  let B := BorelCohomologyRing (ComplexPoint F.over) ℂ
  let : Module Λ B := Module.compHom B
    (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint F.over) ℂ)).toRingHom
  obtain ⟨P,hs,hP⟩ := bigJFixed_component_pull A ta r hr z
  have hL (p) : L p = P (E p) := (hP _).symm
  have hmul : E (p * Polynomial.X ^ n) = (Polynomial.X ^ n : Λ) • E p := by
    change _ = Polynomial.aeval (borelLambda (ComplexPoint F.over) ℂ) (Polynomial.X ^ n : Λ) * _
    rw [← Polynomial.X_pow_mul, map_mul, map_pow, map_pow, Polynomial.aeval_X,
      show E Polynomial.X = _ from (borelTrivialActionPolynomialEquiv_spec _ tf).2]
  have hT : L (q * e) = T (n : ℤ) * L p := by
    rw [hq, hL, hmul, hs, Polynomial.toLaurent_X_pow, ← hL]
  have h1 := laurent_eval_one_of_coeff (cohomologyForm F).toAddMonoidHom q (L (q * e)) (hcap q)
  rw [hT, map_mul, eval₂_T_n, Units.val_one, one_pow, one_mul] at h1
  exact h1.trans (congrArg (cohomologyForm F) hqs)

end HodgeAtoms
