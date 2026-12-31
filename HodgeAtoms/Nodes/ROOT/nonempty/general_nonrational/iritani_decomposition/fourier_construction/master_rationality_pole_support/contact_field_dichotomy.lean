module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.field_weight
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import StacksFrontier.AlgebraicGeometry.Scheme.ResidueFieldEvaluation
import StacksFrontier.AlgebraicGeometry.Variety.Curve.RamificationAlgebraicClosure
import TauCeti.Algebra.Ring.Powers

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Dichotomy for a rational `𝔾_m`-coaction `Φ : K →+* RatFunc K` and a 1-cocycle
`u : (RatFunc K)ˣ`: either the coaction is non-constant and admits a nonzero semi-invariant
`g ∈ K` of nonzero integral weight `b ≠ 0`, or the coaction is constant and a uniform finite
exponent `M ≠ 0` on `t^(intDegree u)` over an infinite set of nonzero scalars forces `u = 1`. -/
theorem fieldCoaction_weight_zero_or_semiInvariant
    {K L : Type*} [Field K] [Field L]
    (Φ : K →+* RatFunc K)
    (hact : ∀ x, ratFuncSubstMul (Φ x) = ratFuncLiftCoeff Φ (Φ x))
    (hcounit : ∀ x c, Φ x = RatFunc.C c → c = x)
    (u : (RatFunc K)ˣ)
    (hcocycle : ratFuncSubstMul (u : RatFunc K) =
      ratFuncLiftCoeff Φ (u : RatFunc K) * RatFunc.C (u : RatFunc K))
    (S : Set L) (hS : S.Infinite) (M : ℕ) (hM : M ≠ 0)
    (hstab : (∀ x, Φ x = RatFunc.C x) →
      (u : RatFunc K) = (RatFunc.X : RatFunc K) ^ (RatFunc.intDegree (u : RatFunc K)) →
      ∀ t ∈ S, t ≠ 0 ∧ (t ^ (RatFunc.intDegree (u : RatFunc K))) ^ M = 1) :
    (∃ (g : K) (b : ℤ), g ≠ 0 ∧ b ≠ 0 ∧ Φ g = RatFunc.C g * RatFunc.X ^ b) ∨
    (u : RatFunc K) = 1 := by
  by_cases htriv : ∀ x : K, Φ x = RatFunc.C x
  · right
    have hlead := fieldCoactionLeadCoeff Φ u hcocycle
    rw [htriv (ratFuncLeadCoeff (u : RatFunc K))] at hlead
    have hlead_ne : ratFuncLeadCoeff (u : RatFunc K) ≠ 0 := by
      have hl := ratFuncLeadCoeff_algebraMap_div
        (p := (u : RatFunc K).num) (u : RatFunc K).denom_ne_zero
      rw [RatFunc.num_div_denom] at hl
      rw [hl]
      exact div_ne_zero
        (Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.num_ne_zero u.ne_zero))
        (Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.denom_ne_zero (u : RatFunc K)))
    have hC_ne : RatFunc.C (ratFuncLeadCoeff (u : RatFunc K)) ≠ 0 := by
      intro h0
      exact hlead_ne (RatFunc.C_injective (by simpa using h0))
    have hu_eq : (u : RatFunc K) =
        (RatFunc.X : RatFunc K) ^ (RatFunc.intDegree (u : RatFunc K)) :=
      (mul_left_cancel₀ hC_ne hlead).symm
    have hdeg_zero : RatFunc.intDegree (u : RatFunc K) = 0 := by
      by_contra hne
      apply hS
      set a : ℤ := RatFunc.intDegree (u : RatFunc K)
      have ha_nat : a.natAbs * M ≠ 0 :=
        mul_ne_zero (Int.natAbs_ne_zero.mpr hne) hM
      refine (TauCeti.finite_setOf_pow_eq_pow (K := L) ha_nat).subset ?_
      intro t ht
      obtain ⟨ht0, hpow⟩ := hstab htriv hu_eq t ht
      change t ^ (a.natAbs * M) = t ^ 0
      rw [pow_zero]
      cases Int.natAbs_eq a with
      | inl hpos =>
        rw [hpos, zpow_natCast, ← pow_mul] at hpow
        exact hpow
      | inr hneg =>
        have ha : a = -(a.natAbs : ℤ) := by omega
        rw [ha, zpow_neg, zpow_natCast, inv_pow, ← pow_mul, inv_eq_one] at hpow
        exact hpow
    rw [hu_eq, hdeg_zero, zpow_zero]
  · left
    push Not at htriv
    obtain ⟨h, hh⟩ := htriv
    refine exists_weight_of_nonconstant_fieldCoaction Φ hact h ?_
    intro c hc
    exact hh (hcounit h c hc ▸ hc)

/-- Nullstellensatz point existence: every nonempty open subset of a scheme locally of finite type
over `Spec ℂ` contains the image of a `Spec ℂ`-section. -/
theorem exists_complex_point_in_open
    {U : AlgebraicGeometry.Scheme.{0}}
    (f : U ⟶ AlgebraicGeometry.Spec (.of ℂ))
    [AlgebraicGeometry.LocallyOfFiniteType f]
    {V : Set U} (hVopen : IsOpen V) (hVne : V.Nonempty) :
    ∃ x : AlgebraicGeometry.Spec (.of ℂ) ⟶ U,
      x ≫ f = 𝟙 (AlgebraicGeometry.Spec (.of ℂ)) ∧
      ∀ z : AlgebraicGeometry.Spec (.of ℂ), x z ∈ V := by
  have : JacobsonSpace (AlgebraicGeometry.Spec (.of ℂ)) := by
    refine ⟨fun {Z} hZ => ?_⟩
    have hcp : closedPoints (AlgebraicGeometry.Spec (.of ℂ)) = Set.univ := by
      ext p
      simp only [Set.mem_univ, iff_true]
      show IsClosed ({p} : Set (AlgebraicGeometry.Spec (.of ℂ)))
      have heq : ({p} : Set (AlgebraicGeometry.Spec (.of ℂ))) = Set.univ := by
        ext q
        simp only [Set.mem_singleton_iff, Set.mem_univ, iff_true]
        exact Subsingleton.elim q p
      rw [heq]
      exact isClosed_univ
    rw [hcp, Set.inter_univ, hZ.closure_eq]
  have : JacobsonSpace U := AlgebraicGeometry.LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨p, hpV, hpcl⟩ :=
    (jacobsonSpace_iff_locallyClosed.mp inferInstance) V hVne hVopen.isLocallyClosed
  let φ : CommRingCat.of ℂ ⟶ U.residueField p :=
    (AlgebraicGeometry.Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appTop ≫ U.Γevaluation p
  let : Algebra ℂ (U.residueField p) := φ.hom.toAlgebra
  have : Module.Finite ℂ (U.residueField p) :=
    Stacks.AlgebraicGeometry.residueField_finite_of_closed_point ℂ f p hpcl
  have : Algebra.IsIntegral ℂ (U.residueField p) :=
    Algebra.IsIntegral.of_finite ℂ (U.residueField p)
  have hbij : Function.Bijective φ.hom :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := U.residueField p)
  let e : CommRingCat.of ℂ ≅ U.residueField p :=
    (RingEquiv.ofBijective φ.hom hbij).toCommRingCatIso
  have he_hom : e.hom = φ := by
    rfl
  refine ⟨AlgebraicGeometry.Spec.map e.inv ≫ U.fromSpecResidueField p, ?_, ?_⟩
  · rw [Category.assoc, Stacks.AlgebraicGeometry.fromSpecResidueField_comp p f,
      ← AlgebraicGeometry.Spec.map_comp]
    change AlgebraicGeometry.Spec.map (φ ≫ e.inv) = 𝟙 _
    rw [← he_hom, Iso.hom_inv_id, AlgebraicGeometry.Spec.map_id]
  · intro z
    rw [AlgebraicGeometry.Scheme.Hom.comp_apply, AlgebraicGeometry.Scheme.fromSpecResidueField_apply]
    exact hpV

end HodgeAtoms
