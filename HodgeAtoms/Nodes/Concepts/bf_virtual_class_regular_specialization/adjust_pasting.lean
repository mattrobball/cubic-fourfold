module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_lift_data
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_lift_data.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.lifted_cell_whisker
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Full faithfulness lets us choose the comparison of the lifted chart
so that the two prescribed side comparisons paste. -/
theorem regularSpecialization_adjustPasting {X X' B B' : StackInGroupoids.{0}}
    {p : X.toSchPseudofunctor ⟶ B.toSchPseudofunctor}
    {p' : X'.toSchPseudofunctor ⟶ B'.toSchPseudofunctor}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {i : B'.toSchPseudofunctor ⟶ B.toSchPseudofunctor}
    (e : g ≫ p ≅ p' ≫ i) (hi : IsClosedImmersion i)
    (W : RelativeConeEmbeddingChart p) (C : RelativeConeEmbeddingChart p')
    (h : C.U ⟶ W.U) (r : C.P ⟶ W.P) (pb : IsPullback C.i h r W.i)
    (a : @Iso _ Pseudofunctor.StrongTrans.homCategory (C.toSource.vcomp g)
      ((schemeStackMap h).vcomp W.toSource))
    (b : @Iso _ Pseudofunctor.StrongTrans.homCategory (C.toTarget.vcomp i)
      ((schemeStackMap r).vcomp W.toTarget)) :
    ∃ o : @Iso _ Pseudofunctor.StrongTrans.homCategory
        ((ofPresheafHom (yoneda.map C.i)).vcomp C.toTarget) (C.toSource.vcomp p'),
      let D : RelativeConeEmbeddingChart p' := { C with overTarget := o }
      chartPastingIsoA e W D = chartPastingIsoB W D h r pb a b := by
  let s : (schemeStack C.U).toSchPseudofunctor ⟶ X'.toSchPseudofunctor := C.toSource
  let t : (schemeStack C.P).toSchPseudofunctor ⟶ B'.toSchPseudofunctor := C.toTarget
  let j : (schemeStack C.U).toSchPseudofunctor ⟶ (schemeStack C.P).toSchPseudofunctor :=
    schemeStackMap C.i
  let z := Bicategory.whiskerRightIso (eqToIso (schemeStackMap_def C.i)) t
  let y := α_ s p' i ≪≫ Bicategory.whiskerLeftIso s e.symm ≪≫ (α_ s g p).symm
  let w := chartPastingIsoB W C h r pb a b
  let u : (j ≫ t) ≫ i ≅ (s ≫ p') ≫ i := w ≪≫ y.symm
  obtain ⟨o, ho⟩ := exists_whiskerRightIso_eq_of_fullyFaithful
    (fun x => (isClosedImmersion_fibrewise_fullyFaithful i hi x.as.unop).2)
    (fun x => (isClosedImmersion_fibrewise_fullyFaithful i hi x.as.unop).1) u
  refine ⟨z.symm ≪≫ o, ?_⟩
  dsimp only
  rw [chartPastingIsoA_def, chartPastingIsoB_def]
  have hw : Bicategory.whiskerRightIso (z ≪≫ z.symm ≪≫ o) i ≪≫ y = w := by
    rw [Iso.self_symm_id_assoc, ho]
    simp [u]
  unfold w at hw
  rw [chartPastingIsoB_def] at hw
  exact hw
end HodgeAtoms.Stack
