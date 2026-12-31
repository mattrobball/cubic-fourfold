module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.evaluation_map
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.evaluation_map

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.unfold.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.formula.api
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped DirectSum Classical Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms
open Stack
open TauCeti.AlgebraicGeometry.Chow (ChowGroup)
set_option backward.isDefEq.respectTransparency false

/-- Homogeneous evaluation push followed by the rational scheme comparison. -/
@[blueprint "HodgeAtoms.trrEvaluation_push"]
def trrEvaluation_push (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (k : ℤ) :
    letI : IsLocallyNoetherian (schemePower Y.over n).left :=
      (schemePower_projective_integral Y n).2.1
    rationalChowGroup (stableMapDMRealization Y n β).X k →
      TensorProduct ℤ ℚ (ChowGroup (schemePower Y.over n).left k) := by
  let Yn := schemePower Y.over n
  have hP := schemePower_projective_integral Y n
  let : IsLocallyNoetherian Yn.left := hP.2.1
  have hS := stableMapDMRealization_properties.{0} Y n β
  let push := chowProperPushforward ℂ k
    ⟨hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.1⟩
    (@schemeStackOver_dm_ft _ Yn hP.2.2.2.2.1 hP.2.2.2.1 hP.2.2.2.2.2)
    (evaluationProductMorphism Y n β)
    (properDMStack_hom_isProper _ _ hS.2.2.2.2.2 (evaluationProductMorphism Y n β))
  let cmp := LinearMap.lTensor ℚ (@exists_addEquiv_chowGroup_schemeStack ℂ _ Yn.left
    ⟨Yn.hom⟩ hP.2.2.2.1 hP.2.1 k).choose.toAddMonoidHom.toIntLinearMap
  exact fun x => cmp (push x)

/-- Evaluate the homogeneous component of a fold of the marked operations. -/
@[blueprint "HodgeAtoms.trrEvaluation_map_eq"]
theorem trrEvaluation_map_eq (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (b : Fin n → ℕ) (k : ℤ)
    (z : ∀ d : ℤ, rationalChowGroup (stableMapDMRealization Y n β).X d) :
    letI : IsLocallyNoetherian (schemePower Y.over n).left :=
      (schemePower_projective_integral Y n).2.1
    trrEvaluation_map Y n β b k z =
      DirectSum.lof ℚ ℤ (fun d => TensorProduct ℤ ℚ (ChowGroup (schemePower Y.over n).left d)) k
        (trrEvaluation_push Y n β k
          (((List.finRange n).flatMap (fun i => List.replicate (b i) i)).foldl
            (fun x i => stableMapPsiPowerStep Y n β i x) z k)) := by
  rfl

/-- Pushing the capped virtual class computes the descendant evaluation cycle. -/
@[blueprint "HodgeAtoms.trrEvaluation_push_descendant"]
theorem trrEvaluation_push_descendant (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (b : Fin n → ℕ) :
    let hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
    letI : SmoothOfRelativeDimension hd.choose Y.structureMap := hd.choose_spec
    let d := (hd.choose : ℤ) + (tangentFirstChernClass Y.over hd.choose).2.2 β + (n : ℤ) - 3 -
      ∑ i : Fin n, (b i : ℤ)
    descendantEvaluationCycle Y n β b =
      trrEvaluation_push Y n β d (descendantPsiCapClass Y n β b d) := by
  intro hd d
  rw [descendantEvaluationCycle_eq]
  rfl

end HodgeAtoms
