module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.support_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cut_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.formula.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_string.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.unfold.api

public noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped DirectSum

namespace HodgeAtoms

open TauCeti.AlgebraicGeometry.Chow (ChowGroup)
open Stack

set_option backward.isDefEq.respectTransparency false

/-- Apply the indicated cotangent operations to any family of Chow classes,
then evaluate and retain the specified dimension in the graded target. -/
@[blueprint "HodgeAtoms.trrEvaluation_map"]
def trrEvaluation_map (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (b : Fin n → ℕ) (k : ℤ) :
    letI : IsLocallyNoetherian (schemePower Y.over n).left :=
      (schemePower_projective_integral Y n).2.1
    (∀ m : ℤ, rationalChowGroup (stableMapDMRealization Y n β).X m) →+
      ⨁ d : ℤ, TensorProduct ℤ ℚ (ChowGroup (schemePower Y.over n).left d) := by
  let Yn := schemePower Y.over n
  have hP := schemePower_projective_integral Y n
  let : IsLocallyNoetherian Yn.left := hP.2.1
  have hS := stableMapDMRealization_properties.{0} Y n β
  let A := fun d : ℤ => TensorProduct ℤ ℚ (ChowGroup Yn.left d)
  let push := chowProperPushforward ℂ k
    ⟨hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.1⟩
    (@schemeStackOver_dm_ft _ Yn hP.2.2.2.2.1 hP.2.2.2.1 hP.2.2.2.2.2)
    (evaluationProductMorphism Y n β)
    (properDMStack_hom_isProper _ _ hS.2.2.2.2.2 (evaluationProductMorphism Y n β))
  let cmp := LinearMap.lTensor ℚ (@exists_addEquiv_chowGroup_schemeStack ℂ _ Yn.left
    ⟨Yn.hom⟩ hP.2.2.2.1 hP.2.1 k).choose.toAddMonoidHom.toIntLinearMap
  let V := ∀ m : ℤ, rationalChowGroup (stableMapDMRealization Y n β).X m
  let step := fun (x : V) (i : Fin n) => stableMapPsiPowerStep Y n β i x
  let marks := (List.finRange n).flatMap (fun i => List.replicate (b i) i)
  refine AddMonoidHom.mk' (fun x : V => DirectSum.lof ℚ ℤ A k
    (cmp (push (marks.foldl step x k)))) ?_
  intro x y
  have h (l : List (Fin n)) (u v : V) :
      l.foldl step (u + v) = l.foldl step u + l.foldl step v := by
    induction l generalizing u v with
    | nil => rfl
    | cons i l ih =>
      simp only [List.foldl_cons, step, map_add]
      exact ih _ _
  rw [h, Pi.add_apply, map_add, map_add, map_add]

/-- Peel off one copy of the first cotangent class before evaluation. -/
@[blueprint "HodgeAtoms.trrEvaluation_map_step"]
theorem trrEvaluation_map_step (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (b : Fin n → ℕ) (a : ℕ) :
    letI : IsLocallyNoetherian (schemePower Y.over (n + 1)).left :=
      (schemePower_projective_integral Y (n + 1)).2.1
    let A := fun d : ℤ => TensorProduct ℤ ℚ (ChowGroup (schemePower Y.over (n + 1)).left d)
    let k := descendantCycleDim Y (n + 1) (Fin.cons (a+1) b) β
    DirectSum.lof ℚ ℤ A _ (descendantEvaluationCycle Y (n + 1) β (Fin.cons (a+1) b)) =
      trrEvaluation_map Y (n + 1) β (Fin.cons a b) k
        (stableMapPsiPowerStep Y (n + 1) β 0 (fun m => virtualFundamentalClass Y (n + 1) β m)) := by
  intro A k
  unfold k
  rw [descendantCycleDim_eq, descendantEvaluationCycle_eq]
  dsimp only
  rw [descendantPsiCapClass_eq_fold]
  have hm :
      (List.finRange (n + 1)).flatMap (fun i => List.replicate ((Fin.cons (a+1) b : Fin (n + 1) → ℕ) i) i) =
      0 :: (List.finRange (n + 1)).flatMap (fun i => List.replicate ((Fin.cons a b : Fin (n + 1) → ℕ) i) i) := by
    simp only [List.finRange_succ, List.flatMap_cons, List.flatMap_map,
      Fin.cons_zero, Fin.cons_succ, List.replicate_succ, List.cons_append]
  rw [hm, List.foldl_cons]
  rfl

end HodgeAtoms
