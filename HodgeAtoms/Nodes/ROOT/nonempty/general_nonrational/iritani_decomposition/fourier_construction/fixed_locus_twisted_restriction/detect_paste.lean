module
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_mono
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofEtaleAtlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

public noncomputable section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- The unitors identify the pasted étale and vertical squares with
the original chart comparison. -/
theorem bigJFixed_detect_paste {C : Type*} [Bicategory C] {Q T S R : C}
    (t : T ⟶ Q) (p : Q ⟶ S) (s : T ⟶ R) (b : R ⟶ S) (e : t ≫ p ≅ s ≫ b) :
    whiskerRightIso (λ_ t) p ≪≫ e =
      ((α_ (𝟙 T) t p) ≪≫ whiskerLeftIso (𝟙 T) (ρ_ (t ≫ p)).symm ≪≫
      (α_ (𝟙 T) (t ≫ p) (𝟙 S)).symm ≪≫ whiskerRightIso ((λ_ (t ≫ p)) ≪≫ e) (𝟙 S) ≪≫
      (α_ s b (𝟙 S))) ≪≫ whiskerLeftIso s (ρ_ b) := by
  apply Iso.ext
  simp only [Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom,whiskerLeftIso_hom,
    Bicategory.comp_whiskerRight,Category.assoc]
  bicategory

end HodgeAtoms.Stack
