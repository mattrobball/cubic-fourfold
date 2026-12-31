module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.descendant_correlators_swap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.formula.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_evaluation_cycle.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.unfold.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
import HodgeAtoms.Nodes.def.chow.stack_chow_scheme_hom_unique
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.formula.api
import all HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.descendant_correlators_swap

public noncomputable section

open AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped TensorProduct

namespace HodgeAtoms

/-- At cycle dimension `k`, the descendant cycle class is the rational projective cycle
class of the evaluation pushforward of the psi-capped virtual class, read at the natural
`Int.ofNat k` degree. -/
theorem descendantCycleClass_eq (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (b : Fin n → ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (k : ℕ) (h : descendantCycleDim Y n b β = Int.ofNat k) :
    letI : AlgebraicGeometry.IsIntegral (schemePower Y.over n).left :=
      (schemePower_projective_integral Y n).1
    letI : IsLocallyNoetherian (schemePower Y.over n).left :=
      (schemePower_projective_integral Y n).2.1
    letI : IsProjective (schemePower Y.over n).hom :=
      (schemePower_projective_integral Y n).2.2.1
    letI : LocallyOfFiniteType ((schemePower Y.over n).left ↘ Spec ↧ℂ) :=
      (schemePower_projective_integral Y n).2.2.2.1
    descendantCycleClass Y n b β k h =
      projectiveCycleClass (schemePower Y.over n) (k : ℤ)
        (psiEvaluationPushforward Y n β b k) := by
  letI : AlgebraicGeometry.IsIntegral (schemePower Y.over n).left :=
    (schemePower_projective_integral Y n).1
  letI : IsLocallyNoetherian (schemePower Y.over n).left :=
    (schemePower_projective_integral Y n).2.1
  letI : IsProjective (schemePower Y.over n).hom :=
    (schemePower_projective_integral Y n).2.2.1
  letI : LocallyOfFiniteType ((schemePower Y.over n).left ↘ Spec ↧ℂ) :=
    (schemePower_projective_integral Y n).2.2.2.1
  let Yn := schemePower Y.over n
  let hP := schemePower_projective_integral Y n
  let hS := Stack.stableMapDMRealization_properties.{0} Y n β
  letI : Yn.left.Over (Spec (.of ℂ)) := ⟨Yn.hom⟩
  let C := fun z : ℤ =>
    LinearMap.lTensor ℚ (@Stack.exists_addEquiv_chowGroup_schemeStack ℂ _ Yn.left
        ⟨Yn.hom⟩ hP.2.2.2.1 hP.2.1 z).choose.toAddMonoidHom.toIntLinearMap
      (Stack.chowProperPushforward ℂ z
        ⟨hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.1⟩
        (@Stack.schemeStackOver_dm_ft _ Yn hP.2.2.2.2.1 hP.2.2.2.1 hP.2.2.2.2.2)
        (evaluationProductMorphism Y n β)
        (Stack.properDMStack_hom_isProper _ _ hS.2.2.2.2.2 (evaluationProductMorphism Y n β))
        (descendantPsiCapClass Y n β b z))
  have hC : descendantEvaluationCycle Y n β b = C (descendantCycleDim Y n b β) :=
    descendantEvaluationCycle_eq Y n β b
  have hK : C k = psiEvaluationPushforward Y n β b k := by
    have he := Stack.chowGroupSchemeStackHom_eq_of_compat ℂ Yn.left (k : ℤ)
      (Stack.exists_addEquiv_chowGroup_schemeStack ℂ Yn.left (k : ℤ)).choose.toAddMonoidHom
      (Stack.exists_addEquiv_chowGroup_schemeStack ℂ Yn.left (k : ℤ)).choose_spec
    dsimp only [C]
    rw [he]
    rfl
  have transport (i j : ℤ) (e : i = j) :
      HEq (projectiveCycleClass Yn i (C i)) (projectiveCycleClass Yn j (C j)) := by
    subst j
    rfl
  unfold descendantCycleClass
  dsimp only
  rw [eq_mp_eq_cast, cast_eq_iff_heq, hC, ← hK]
  exact transport _ _ h

end HodgeAtoms
