module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.comparison_data.target_map_from_points
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.fibre_iso
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans.liftStrongTrans_api
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.catULift_map_api

import HodgeAtoms.Nodes.def.stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
public noncomputable section

open CategoryTheory CategoryTheory.Limits Bicategory AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
/-- After lowering hom universes, the fibre inclusions into a curve presentation
are jointly essentially surjective, fully faithful and disjoint on arrows. -/
theorem slicePresentation_fibre_cover
    {S : Scheme.{0}} {U : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1,1}}
    {P : SchPseudofunctor.{0}}
    {i : U ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension U)}
    (hi : IsSliceInclusion.{1,0,1,1} U i)
    (e : sliceExtension U ⟶ P.comp catULift.{1})
    (T : Scheme.{0}) (he : (e.app ⟨op T⟩).toFunctor.IsEquivalence) :
    let J := fun g : T ⟶ S => inclFibre (F := U) T g ⋙ (e.app ⟨op T⟩).toFunctor ⋙
      (ULiftHom.down : ULiftHom.{1} (P.obj ⟨op T⟩) ⥤ P.obj ⟨op T⟩)
    (∀ g, Nonempty (J g).FullyFaithful) ∧
    (∀ a, ∃ g x, Nonempty ((J g).obj x ≅ a)) ∧
    ∀ g h x y, ((J g).obj x ⟶ (J h).obj y) → g = h := by
  intro J
  let L : (sliceExtension U).obj ⟨op T⟩ ≌ P.obj ⟨op T⟩ :=
    (e.app ⟨op T⟩).toFunctor.asEquivalence.trans (ULiftHom.equiv (C := P.obj ⟨op T⟩) : P.obj ⟨op T⟩ ≌ ULiftHom.{1} (P.obj ⟨op T⟩)).symm
  let H := L.functor
  have : H.IsEquivalence := Equivalence.isEquivalence_functor L
  refine ⟨?_, ?_, ?_⟩
  · intro g
    have : (inclFibre (F := U) T g).Full := inclFibre_full T g
    have : (inclFibre (F := U) T g).Faithful := inclFibre_faithful T g
    exact ⟨(Functor.FullyFaithful.ofFullyFaithful (inclFibre (F := U) T g)).comp
      (Functor.FullyFaithful.ofFullyFaithful H)⟩
  · intro a
    obtain ⟨g,x,⟨hx⟩⟩ := exists_sliceLift_of_isSliceInclusion hi (H.objPreimage a)
    have h : (i.app ⟨op (Over.mk g)⟩).toFunctor = inclFibre (F := U) T g :=
      hi.1 (Over.mk g)
    exact ⟨g,x,⟨H.mapIso (eqToIso (congrArg (fun F => F.obj x) h.symm) ≪≫ hx) ≪≫
      H.objObjPreimageIso a⟩⟩
  · intro g h x y f
    let k : (inclFibre (F := U) T g).obj x ⟶ (inclFibre (F := U) T h).obj y :=
      H.preimage f
    exact SliceExtension.g_eq_of_hom k

end HodgeAtoms.Stack
