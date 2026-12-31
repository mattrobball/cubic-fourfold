module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.site_equivalence
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_over
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_equivalence
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.is_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence

public section
open CategoryTheory AlgebraicGeometry Opposite Bicategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans
open CategoryTheory.Pseudofunctor.CoGrothendieck (map)
namespace HodgeAtoms.Stack.CotangentLocal

set_option backward.isDefEq.respectTransparency false in
/-- Changing sites preserves the total presentation and its strict projection square. -/
theorem chartForwardPresentation_over {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    {N : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (π : N ⟶ sliceExtension F)
    (Q : LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ ⥤ᵖ Cat.{1,2}) :
    let e := cotangentBigFlatSiteEquivalence F
    let Fbig := (F.comp catULift.{1}).comp catObjectULift.{2}
    let E := sliceExtensionTotalComparison F ⋙ AsSmall.up ⋙ e.inverse
    let P := e.functor.op.toPseudofunctor.comp Q
    ∀ (m : N.CoGrothendieck ≌ (totalStack (X := Fbig) P).CoGrothendieck),
    m.functor ⋙ map (totalStackProj P) = map π ⋙ E →
    let n := m.functor ⋙ totalStackComparison P ⋙ coGrothendieckPrecomp e.functor Q
    n.IsEquivalence ∧ (E ⋙ e.functor).IsEquivalence ∧
      n ⋙ Pseudofunctor.CoGrothendieck.forget Q = map π ⋙ E ⋙ e.functor := by
  intro e Fbig E P m hm n
  have := sliceExtensionTotalComparison_isEquivalence F
  have : (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck).IsEquivalence :=
    (AsSmall.equiv (C := F.CoGrothendieck)).isEquivalence_functor
  have := totalStackComparison_isEquivalence P
  have := coGrothendieckPrecomp_isEquivalence e.functor Q
  refine ⟨by unfold n; infer_instance, by unfold E; infer_instance, ?_⟩
  have h : coGrothendieckPrecomp e.functor Q ⋙ Pseudofunctor.CoGrothendieck.forget Q =
      Pseudofunctor.CoGrothendieck.forget P ⋙ e.functor := rfl
  dsimp only [n]
  rw [Functor.assoc, Functor.assoc, h, ← Functor.assoc (totalStackComparison P),
    totalStackComparison_over, ← Functor.assoc, hm, Functor.assoc]

end HodgeAtoms.Stack.CotangentLocal
