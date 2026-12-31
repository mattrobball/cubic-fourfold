module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.inverseEulerProduct.api
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.freeLineEuler
public import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.eulerFactorComparison
import Mathlib.Algebra.Group.Units.Hom
public import Other.AlgebraicGeometry.SmoothProjectiveVariety


public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open scoped BigOperators TensorProduct

namespace HodgeAtoms

/-- If every bundle in a weight family vanishes for weights with absolute value at least two,
then all its Euler units in that range are trivial. -/
theorem seidelWeightSplit_hunit_of_isZero
    (F : SmoothProjectiveComplexVariety)
    (V : ℤ → FiniteLocallyFreeSheaf F.scheme)
    (hzero : ∀ α : ℤ, 2 ≤ |α| → IsZero (V α).obj) :
    letI : MulAction ℂˣ (ComplexPoint F.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint F.over)
    ∀ (α b : ℤ) (hχ : α ≠ 0 ∨ b ≠ 0), 2 ≤ |α| →
      seidelBundleEulerUnit F (V α) α b hχ = 1 := by
  let : MulAction ℂˣ (ComplexPoint F.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  let : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint F.over)
  intro α b hχ hα
  exact seidelBundleEulerUnit_eq_one_of_isZero F (V α) (hzero α hα) α b hχ

/-- If the weight `-1` bundle of a weight family is isomorphic to the free line bundle and all
higher weight bundles vanish, then the split inverse Euler index has underlying value
`((-λ)(-λ-z))⁻¹`. -/
theorem seidelWeightSplitInverseEulerIndex_val_eq_X_of_iso_free_punit
    (F : SmoothProjectiveComplexVariety)
    (V : ℤ → FiniteLocallyFreeSheaf F.scheme)
    (hzero : ∀ α : ℤ, 2 ≤ |α| → IsZero (V α).obj)
    (e : (V (-1)).obj ≅ SheafOfModules.free (R := F.scheme.ringCatSheaf) PUnit) :
    letI : MulAction ℂˣ (ComplexPoint F.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint F.over)
    (seidelWeightSplitInverseEulerIndex F V).val.val =
      Ring.inverse ((-localizedLambda (ComplexPoint F.over)) *
        (-localizedLambda (ComplexPoint F.over) - localizedZ (ComplexPoint F.over))) := by
  let : MulAction ℂˣ (ComplexPoint F.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  let : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint F.over)
  let u0 := seidelBundleEulerUnit F (V (-1)) (-1) 0 (by norm_num)
  let um := seidelBundleEulerUnit F (V (-1)) (-1) (-1) (by norm_num)
  have hunit := seidelWeightSplit_hunit_of_isZero F V hzero
  rw [seidelWeightSplitInverseEulerIndex_eq_inverse_pair F V hunit]
  change ((((u0 * um)⁻¹ : (Subring.center
      (LocalizedBorelLoopCohomology (ComplexPoint F.over) ℂ))ˣ).val.val :
        LocalizedBorelLoopCohomology (ComplexPoint F.over) ℂ)) = _
  have hinv : ((u0 * um)⁻¹).val.val = Ring.inverse (u0.val.val * um.val.val) :=
    (Ring.inverse_unit (Units.map (Subring.center
      (LocalizedBorelLoopCohomology (ComplexPoint F.over) ℂ)).subtype.toMonoidHom
        (u0 * um))).symm
  rw [hinv]
  have hu0 : u0.val.val = -localizedLambda (ComplexPoint F.over) := by
    change (seidelBundleEulerUnit F (V (-1)) (-1) 0 (by norm_num)).val.val = _
    rw [seidelBundleEulerUnit_of_iso_free_punit F (V (-1)) e 0 (by norm_num)]
    simp
  have hum : um.val.val =
      -localizedLambda (ComplexPoint F.over) - localizedZ (ComplexPoint F.over) := by
    change (seidelBundleEulerUnit F (V (-1)) (-1) (-1) (by norm_num)).val.val = _
    rw [seidelBundleEulerUnit_of_iso_free_punit F (V (-1)) e (-1) (by norm_num)]
    rw [show ((-1 : ℤ) : ℂ) = -1 by norm_num, neg_one_smul ℂ (localizedZ (ComplexPoint F.over)), sub_eq_add_neg]
  rw [hu0, hum]

/-- If the weight `-1` bundle is zero and all higher weight bundles vanish, then the split
inverse Euler index has underlying value `1`. -/
theorem seidelWeightSplitInverseEulerIndex_val_eq_one_of_isZero
    (F : SmoothProjectiveComplexVariety)
    (V : ℤ → FiniteLocallyFreeSheaf F.scheme)
    (hzero : ∀ α : ℤ, 2 ≤ |α| → IsZero (V α).obj)
    (hminus : IsZero (V (-1)).obj) :
    letI : MulAction ℂˣ (ComplexPoint F.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint F.over)
    (seidelWeightSplitInverseEulerIndex F V).val.val = 1 := by
  let : MulAction ℂˣ (ComplexPoint F.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  let : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint F.over)
  have hunit := seidelWeightSplit_hunit_of_isZero F V hzero
  rw [seidelWeightSplitInverseEulerIndex_eq_one_of_isZero F V hunit hminus]
  rfl

/-- A central lift of the algebraic normal Chern polynomial computes the two
surviving factors of the index, independently of the positive weight bundle. -/
theorem seidelWeightSplitInverseEulerIndex_eq_of_normal_factors
    (F : SmoothProjectiveComplexVariety)
    (V : ℤ → FiniteLocallyFreeSheaf F.scheme)
    (hzero : ∀ α : ℤ, 2 ≤ |α| → IsZero (V α).obj)
    (r : ℕ) (hr : FiniteLocallyFreeSheaf.isConstantRank F.scheme r (V (-1))) :
    letI : MulAction ℂˣ (ComplexPoint F.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint F.over)
    ∀ factor : ℤ → (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint F.over) ℂ))ˣ,
      (∀ b, (factor b).val.val =
        masterNormalFactorZNeg (ComplexPoint F.over) r
          (fun i => algebraicBundleChernClass F.over r ⟨V (-1), hr⟩ ℂ
            (i.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))) b) →
      seidelWeightSplitInverseEulerIndex F V = (factor 0 * factor (-1))⁻¹ := by
  let : MulAction ℂˣ (ComplexPoint F.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  let : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint F.over)
  have he : (V (-1)).rank (genericPoint F.scheme) = r :=
    (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mp hr _
  subst r
  intro factor hf
  have hu (b : ℤ) (h : (-1 : ℤ) ≠ 0 ∨ b ≠ 0) :
      seidelBundleEulerUnit F (V (-1)) (-1) b h = factor b := by
    apply Units.ext
    apply Subtype.ext
    exact (seidelBundleEulerUnit_neg_one_eq_masterNormalFactorZNeg F (V (-1)) b h).trans
      ((masterNormalFactorZNeg_singular_eq_algebraic F _ ⟨V (-1), hr⟩ b).trans (hf b).symm)
  rw [seidelWeightSplitInverseEulerIndex_eq_inverse_pair F V
    (seidelWeightSplit_hunit_of_isZero F V hzero), hu, hu]

end HodgeAtoms

end
