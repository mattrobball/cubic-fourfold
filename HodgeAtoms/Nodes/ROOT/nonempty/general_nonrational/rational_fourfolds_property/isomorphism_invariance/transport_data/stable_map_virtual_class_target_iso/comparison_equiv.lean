module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.extend_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.stack_contraction
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import StacksFrontier.CategoryTheory.Limits.FilteredColimitCatGroupoid
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans.liftStrongTrans_api
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.catULift_map_api

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans


namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Transport a comparison of the extension of a large slice pseudofunctor
with a lifted stack across equivalences on both sides. -/
theorem transport_absolute_comparison {S : Scheme.{0}}
    {G G' : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1,1}}
    {U U' : StackInGroupoids.{0}}
    (m : G' ⟶ G) (hm : ∀ T, (m.app T).toFunctor.IsEquivalence)
    (c : U'.toSchPseudofunctor ⟶ U.toSchPseudofunctor)
    (hc : ∀ T, (c.app T).toFunctor.IsEquivalence)
    {i : G ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension G)}
    {i' : G' ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension G')}
    (hi : IsSliceInclusion.{1,0,1,1} G i) (hi' : IsSliceInclusion.{1,0,1,1} G' i')
    (a : sliceExtension G ⟶ U.toSchPseudofunctor.comp catULift.{1})
    (ha : ∀ W : Scheme.{0}, (a.app ⟨op W⟩).toFunctor.IsEquivalence) :
    ∃ a' : sliceExtension G' ⟶ U'.toSchPseudofunctor.comp catULift.{1},
      (∀ W : Scheme.{0}, (a'.app ⟨op W⟩).toFunctor.IsEquivalence) ∧
      Nonempty (i' ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft
        (a' ≫ liftStrongTrans.{1} c) ≅
        m ≫ i ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft a) := by
  have hG : ∀ T : Scheme.{0}ᵒᵖ, IsGroupoid ((sliceExtension G).obj ⟨T⟩) := by
    intro T
    haveI := ha T.unop
    let E := ULiftHom.equiv.{0,1,1} (C := U.toSchPseudofunctor.obj ⟨T⟩)
    exact Stacks.CategoryTheory.isGroupoid_of_fullyFaithful
      ((a.app ⟨T⟩).toFunctor ⋙ E.inverse)
  obtain ⟨L, hL, ⟨d⟩⟩ := extend_large_slice_equiv m hm hG hi' hi
  let b := liftStrongTrans.{1} c
  haveI hb : ∀ T, (b.app T).toFunctor.IsEquivalence := by
    intro T
    haveI := hc T
    unfold b
    rw [liftStrongTrans_app, catULift_map_toFunctor]
    change ((ULiftHom.equiv.{0,1,1} (C := U'.toSchPseudofunctor.obj T)).inverse ⋙
      (c.app T).toFunctor ⋙
      (ULiftHom.equiv.{0,1,1} (C := U.toSchPseudofunctor.obj T)).functor).IsEquivalence
    infer_instance
  let E := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence b
  let A := L ≫ a
  refine ⟨A ≫ E.inv, ?_, ?_⟩
  · intro W
    haveI := hL W
    haveI := ha W
    haveI := E.isEquivalence_inv_app ⟨op W⟩
    unfold A
    simp only [Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor]
    infer_instance
  · let R := (Over.forget S).op.toPseudofunctor
    have e : (A ≫ E.inv) ≫ b ≅ L ≫ a :=
      associator A E.inv b ≪≫ whiskerLeftIso A E.counit ≪≫ rightUnitor A
    obtain ⟨r⟩ := nonempty_whiskerLeft_iso R e
    exact ⟨whiskerLeftIso i' (r ≪≫ R.whiskerLeftComp L a) ≪≫
      (associator i' (R.whiskerLeft L) (R.whiskerLeft a)).symm ≪≫
      whiskerRightIso d (R.whiskerLeft a) ≪≫ associator m i (R.whiskerLeft a)⟩

end HodgeAtoms.Stack
