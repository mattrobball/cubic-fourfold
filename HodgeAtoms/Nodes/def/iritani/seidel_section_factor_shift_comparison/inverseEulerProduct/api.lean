module

public import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.inverseEulerProduct
import all HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.inverseEulerProduct
import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.euler_class.api
public import HodgeAtoms.Nodes.«def».algebraic_bundle_singular_chern_character
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import HodgeAtoms.Nodes.«def».singular_chern_character.api
public import HodgeAtoms.Nodes.«def».iritani.complex_vector_bundle_grothendieck_chern_public.masterNormalChernClass
public import HodgeAtoms.Nodes.«def».iritani.complex_vector_bundle_grothendieck_chern_public.masterNormalChernClass_congr
import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points.api
import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.rank_generic_point
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.weight_split_index.api
import HodgeAtoms.Nodes.«def».singular_chern_character
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public noncomputable section

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open scoped BigOperators

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Unfolding of `seidelH1Dim`. -/
theorem seidelH1Dim_eq (α b : ℤ) :
    seidelH1Dim α b = Module.finrank ℂ (seidelLineCohomologyWeightSpace α b true) := by
  rfl

/-- Unfolding of `seidelH0Dim`. -/
theorem seidelH0Dim_eq (α b : ℤ) :
    seidelH0Dim α b = Module.finrank ℂ (seidelLineCohomologyWeightSpace α b false) := by
  rfl

theorem seidelLineCohomologyWeightSpace_finrank_zero_pair (α b : ℤ)
    (h : ¬ (α ≤ b ∧ b ≤ 0) ∧ ¬ (1 ≤ b ∧ b < α)) :
    seidelH1Dim α b = 0 ∧ seidelH0Dim α b = 0 :=
  seidelLineDim_support α b h

theorem seidelH1Dim_neg_one (b : ℤ) : seidelH1Dim (-1) b = 0 := by
  rw [seidelH1Dim_eq, seidelLineCohomologyWeightSpace_finrank,
    ite_eq_left rfl, ite_eq_right (by omega : ¬ (1 ≤ b ∧ b < -1))]

theorem seidelH0Dim_neg_one {b : ℤ} (hb : b = -1 ∨ b = 0) :
    seidelH0Dim (-1) b = 1 := by
  rcases hb with rfl | rfl
  · rw [seidelH0Dim_eq, seidelLineCohomologyWeightSpace_finrank,
      ite_eq_right (by decide : ¬ ((false : Bool) = true)), ite_eq_left (by omega)]
  · rw [seidelH0Dim_eq, seidelLineCohomologyWeightSpace_finrank,
      ite_eq_right (by decide : ¬ ((false : Bool) = true)), ite_eq_left (by omega)]

theorem mulSupport_inverseEulerFactor_subset (F : SmoothProjectiveComplexVariety)
    (V : ℤ → FiniteLocallyFreeSheaf F.scheme)
    (hunit : ∀ (α b : ℤ) (hχ : α ≠ 0 ∨ b ≠ 0), 2 ≤ |α| →
      seidelBundleEulerUnit F (V α) α b hχ = 1) :
    Function.mulSupport (fun χ : ℤ × ℤ =>
      if hχ : χ.1 ≠ 0 ∨ χ.2 ≠ 0 then
        (seidelBundleEulerUnit F (V χ.1) χ.1 χ.2 hχ) ^ seidelH1Dim χ.1 χ.2 *
          (seidelBundleEulerUnit F (V χ.1) χ.1 χ.2 hχ)⁻¹ ^ seidelH0Dim χ.1 χ.2
        else 1) ⊆ ↑({(-1, -1), (-1, 0)} : Finset (ℤ × ℤ)) := by
    intro χ hχmem
    obtain ⟨χ1, χ2⟩ := χ
    simp only [Function.mulSupport, Set.mem_ofPred_eq] at hχmem
    show (χ1, χ2) ∈ ({(-1, -1), (-1, 0)} : Finset (ℤ × ℤ))
    by_cases hχ : χ1 ≠ 0 ∨ χ2 ≠ 0
    · rw [dite_eq_left hχ] at hχmem
      by_cases h2 : (2 : ℤ) ≤ |χ1|
      · rw [hunit χ1 χ2 hχ h2] at hχmem
        simp at hχmem
      · have h1 : (-2 : ℤ) < χ1 ∧ χ1 < 2 := abs_lt.mp (not_le.mp h2)
        obtain ⟨h11, h12⟩ := h1
        interval_cases χ1
        · -- χ1 = -1
          have hH1 := seidelH1Dim_neg_one χ2
          by_cases hb : χ2 = -1 ∨ χ2 = 0
          · rcases hb with hb1 | hb1
            · rw [hb1]
              exact Finset.mem_insert.mpr (Or.inl rfl)
            · rw [hb1]
              exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
          · have hb' : χ2 ≠ -1 ∧ χ2 ≠ 0 :=
              ⟨fun h => hb (Or.inl h), fun h => hb (Or.inr h)⟩
            have hz := seidelLineCohomologyWeightSpace_finrank_zero_pair (-1) χ2
              ⟨by omega, by omega⟩
            rw [hH1, hz.2] at hχmem
            simp at hχmem
        · -- χ1 = 0
          by_cases hb : χ2 = 0
          · rw [hb] at hχ
            simp at hχ
          · obtain ⟨h1dim, h0dim⟩ := seidelLineCohomologyWeightSpace_finrank_zero_pair 0 χ2
              ⟨by omega, by omega⟩
            rw [h1dim, h0dim] at hχmem
            simp at hχmem
        · -- χ1 = 1
          obtain ⟨h1dim, h0dim⟩ := seidelLineCohomologyWeightSpace_finrank_zero_pair 1 χ2
            ⟨by omega, by omega⟩
          rw [h1dim, h0dim] at hχmem
          simp at hχmem
    · rw [dite_eq_right hχ] at hχmem
      simp at hχmem

/-- The Euler unit of a zero bundle is `1`. -/
theorem seidelBundleEulerUnit_eq_one_of_isZero (F : SmoothProjectiveComplexVariety)
    (V : FiniteLocallyFreeSheaf F.scheme) (hV : IsZero V.obj) (α b : ℤ) (hχ : α ≠ 0 ∨ b ≠ 0) :
    letI : MulAction ℂˣ (ComplexPoint F.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint F.over)
    seidelBundleEulerUnit F V α b hχ = 1 := by
  let : MulAction ℂˣ (ComplexPoint F.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  let : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint F.over)
  have hrank : V.rank (genericPoint F.scheme) = 0 :=
    (FiniteLocallyFreeSheaf.isZero_obj_iff_forall_rank_eq_zero V).mp hV _
  have hch0 : ∀ (r : ℕ) (E : FiniteLocallyFreeSheaf.FixedRank F.over.left r),
      DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint F.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) (2 * 0)
        ((algebraicBundleSingularChernCharacter F.over r E ℂ).1 0) = 1 := by
    intro r E
    have heq := algebraicBundleSingularChernCharacter_eq F.over r E
      (exists_topologicalVectorBundleOnPointsAtlas F.over r E).some ℂ
    have hc0 : (algebraicBundleSingularChernCharacter F.over r E ℂ).1 0 =
        (singularChernCharacter (ComplexPoint F.over) (Fin r → ℂ)
          (topologicalVectorBundleOnPoints F.over r E
            (exists_topologicalVectorBundleOnPointsAtlas F.over r E).some).Fiber ℂ).1 0 :=
      congrFun (congrArg Prod.fst heq) 0
    have hf := singularChernCharacter_fst_of_le (ComplexPoint F.over) (Fin r → ℂ)
      (topologicalVectorBundleOnPoints F.over r E
        (exists_topologicalVectorBundleOnPointsAtlas F.over r E).some).Fiber ℂ
      (0 : Fin (Module.finrank ℂ (Fin r → ℂ) + 1))
    have hs : masterNormalChernClass (ComplexPoint F.over) (Fin r → ℂ)
        (topologicalVectorBundleOnPoints F.over r E
          (exists_topologicalVectorBundleOnPointsAtlas F.over r E).some).Fiber ℂ
        (0 : Fin (Module.finrank ℂ (Fin r → ℂ) + 1)) = 1 :=
      (masterNormalChernClass_spec (ComplexPoint F.over) (Fin r → ℂ)
        (topologicalVectorBundleOnPoints F.over r E
          (exists_topologicalVectorBundleOnPointsAtlas F.over r E).some).Fiber ℂ).1
    simp only [Fin.val_zero] at hf
    rw [hc0]
    exact hf.trans hs
  have hcoeff0 : (gradedBundleEquivariantEulerClass F {1} (fun _ => V)).coeff (0 : ℤ) = 1 := by
    rw [gradedBundleEquivariantEulerClass_singleton_one F V]
    have hsum1 : V.rank (genericPoint F.scheme) + 1 = 1 := by rw [hrank]
    rw [hsum1, Finset.sum_range_one, Nat.sub_zero, LaurentPolynomial.coeff_C_mul_T]
    rw [show ((V.rank (genericPoint F.scheme) : ℕ) : ℤ) = 0 from by rw [hrank]; norm_num]
    rw [ite_eq_left rfl]
    rw [show (((1 : ℤ) : ℂ) ^ (V.rank (genericPoint F.scheme))) = 1 from by rw [hrank]; norm_num]
    rw [one_smul]
    exact hch0 (V.rank (genericPoint F.scheme)) ⟨V, isConstantRank_rank_genericPoint V⟩
  have hspec := seidelBundleEulerUnit_spec F V α b hχ
  have hspec1 : V.rank (genericPoint F.scheme) + 1 = 1 := by rw [hrank]
  rw [hspec1] at hspec
  rw [Finset.sum_range_one] at hspec
  rw [show (((0 : ℕ) : ℤ) = (0 : ℤ)) from rfl] at hspec
  rw [pow_zero, mul_one] at hspec
  rw [hcoeff0, map_one] at hspec
  apply Units.ext
  apply Subtype.ext
  exact hspec

/-- If the Euler units of the weight `α ≥ 2` (resp. `α ≤ -2`) characters are trivial, then the
split index is the inverse of the product of the two `(-1)` Euler units. -/
theorem seidelWeightSplitInverseEulerIndex_eq_inverse_pair (F : SmoothProjectiveComplexVariety)
    (V : ℤ → FiniteLocallyFreeSheaf F.scheme)
    (hunit : ∀ (α b : ℤ) (hχ : α ≠ 0 ∨ b ≠ 0), 2 ≤ |α| →
      seidelBundleEulerUnit F (V α) α b hχ = 1) :
    letI : MulAction ℂˣ (ComplexPoint F.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint F.over)
    seidelWeightSplitInverseEulerIndex F V =
      ((seidelBundleEulerUnit F (V (-1)) (-1) 0 (.inl (by norm_num)) *
        seidelBundleEulerUnit F (V (-1)) (-1) (-1) (.inl (by norm_num)))⁻¹) := by
  let : MulAction ℂˣ (ComplexPoint F.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  let : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint F.over)
  classical
  let : CommRing (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint F.over) ℂ)) :=
    Subring.instCommRingSubtypeMemCenter
  let : CommMonoid (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint F.over) ℂ))ˣ :=
    inferInstance
  have hunfold : seidelLiftedInverseEulerProduct F V =
      ∏ᶠ χ : ℤ × ℤ,
        if hχ : χ.1 ≠ 0 ∨ χ.2 ≠ 0 then
          (seidelBundleEulerUnit F (V χ.1) χ.1 χ.2 hχ) ^ seidelH1Dim χ.1 χ.2 *
            (seidelBundleEulerUnit F (V χ.1) χ.1 χ.2 hχ)⁻¹ ^ seidelH0Dim χ.1 χ.2
        else 1 := rfl
  rw [seidelWeightSplitInverseEulerIndex_eq_liftedProduct F V, hunfold]
  have hmulSupport := mulSupport_inverseEulerFactor_subset F V hunit
  rw [finprod_eq_finsetProd_of_mulSupport_subset _ hmulSupport]
  rw [Finset.prod_insert (by decide : ((-1, (-1)) : ℤ × ℤ) ∉ ({((-1 : ℤ), (0 : ℤ))} : Finset (ℤ × ℤ)))]
  rw [Finset.prod_singleton]
  have hH1a := seidelH1Dim_neg_one (0 : ℤ)
  have hH1b := seidelH1Dim_neg_one (-1 : ℤ)
  have hH00 := seidelH0Dim_neg_one (b := (0 : ℤ)) (Or.inr rfl)
  have hH0n := seidelH0Dim_neg_one (b := (-1 : ℤ)) (Or.inl rfl)
  rw [dite_eq_left (show (-1 : ℤ) ≠ 0 ∨ (-1 : ℤ) ≠ 0 from .inl (by norm_num)),
    dite_eq_left (show (-1 : ℤ) ≠ 0 ∨ (0 : ℤ) ≠ 0 from .inl (by norm_num))]
  rw [hH1a, hH1b, hH00, hH0n]
  simp [pow_one, mul_inv_rev]

/-- If the Euler units of the weight `α ≥ 2` (resp. `α ≤ -2`) characters are trivial and the
weight `-1` bundle is zero, then the split index is `1`. -/
theorem seidelWeightSplitInverseEulerIndex_eq_one_of_isZero (F : SmoothProjectiveComplexVariety)
    (V : ℤ → FiniteLocallyFreeSheaf F.scheme)
    (hunit : ∀ (α b : ℤ) (hχ : α ≠ 0 ∨ b ≠ 0), 2 ≤ |α| →
      seidelBundleEulerUnit F (V α) α b hχ = 1)
    (hzero : IsZero (V (-1)).obj) :
    letI : MulAction ℂˣ (ComplexPoint F.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint F.over)
    seidelWeightSplitInverseEulerIndex F V = 1 := by
  let : MulAction ℂˣ (ComplexPoint F.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  let : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint F.over)
  classical
  let : CommRing (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint F.over) ℂ)) :=
    Subring.instCommRingSubtypeMemCenter
  let : CommMonoid (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint F.over) ℂ))ˣ :=
    inferInstance
  have hunfold : seidelLiftedInverseEulerProduct F V =
      ∏ᶠ χ : ℤ × ℤ,
        if hχ : χ.1 ≠ 0 ∨ χ.2 ≠ 0 then
          (seidelBundleEulerUnit F (V χ.1) χ.1 χ.2 hχ) ^ seidelH1Dim χ.1 χ.2 *
            (seidelBundleEulerUnit F (V χ.1) χ.1 χ.2 hχ)⁻¹ ^ seidelH0Dim χ.1 χ.2
        else 1 := rfl
  rw [seidelWeightSplitInverseEulerIndex_eq_liftedProduct F V, hunfold]
  have hmulSupport := mulSupport_inverseEulerFactor_subset F V hunit
  rw [finprod_eq_finsetProd_of_mulSupport_subset _ hmulSupport]
  rw [Finset.prod_insert (by decide : ((-1, (-1)) : ℤ × ℤ) ∉ ({((-1 : ℤ), (0 : ℤ))} : Finset (ℤ × ℤ)))]
  rw [Finset.prod_singleton]
  have hH1a := seidelH1Dim_neg_one (0 : ℤ)
  have hH1b := seidelH1Dim_neg_one (-1 : ℤ)
  have hH00 := seidelH0Dim_neg_one (b := (0 : ℤ)) (Or.inr rfl)
  have hH0n := seidelH0Dim_neg_one (b := (-1 : ℤ)) (Or.inl rfl)
  have hzero_val : seidelBundleEulerUnit F (V (-1)) (-1) 0 (.inl (by norm_num)) = 1 :=
    seidelBundleEulerUnit_eq_one_of_isZero F (V (-1)) hzero (-1) 0 (.inl (by norm_num))
  have hzero_val' : seidelBundleEulerUnit F (V (-1)) (-1) (-1) (.inl (by norm_num)) = 1 :=
    seidelBundleEulerUnit_eq_one_of_isZero F (V (-1)) hzero (-1) (-1) (.inl (by norm_num))
  rw [dite_eq_left (show (-1 : ℤ) ≠ 0 ∨ (-1 : ℤ) ≠ 0 from .inl (by norm_num)),
    dite_eq_left (show (-1 : ℤ) ≠ 0 ∨ (0 : ℤ) ≠ 0 from .inl (by norm_num))]
  rw [hH1a, hH1b, hH00, hH0n, hzero_val, hzero_val']
  simp

end HodgeAtoms
