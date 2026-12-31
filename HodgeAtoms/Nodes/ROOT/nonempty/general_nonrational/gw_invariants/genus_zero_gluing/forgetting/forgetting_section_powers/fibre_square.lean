module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.comparison_data.target_map_from_points
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.fibre_iso
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans.liftStrongTrans_api
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.catULift_map_api

import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public noncomputable section

open CategoryTheory CategoryTheory.Limits Bicategory AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
/-- The comparison of a contraction with its slice map, on the actual
fibre functors with hom universes lowered. -/
theorem slicePresentation_fibre_square
    {S : Scheme.{0}} {U V : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1,1}}
    {P Q : SchPseudofunctor.{0}}
    {i : U ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension U)}
    {j : V ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension V)}
    (hi : IsSliceInclusion.{1,0,1,1} U i)
    (hj : IsSliceInclusion.{1,0,1,1} V j)
    (e : sliceExtension U ⟶ P.comp catULift.{1})
    (k : sliceExtension V ⟶ Q.comp catULift.{1})
    (r : U ⟶ V) (R : P ⟶ Q) (T : Scheme.{0}) (g : T ⟶ S) :
    let A := (Over.forget S).op.toPseudofunctor
    let J := inclFibre (F := U) T g ⋙ (e.app ⟨op T⟩).toFunctor ⋙
      (ULiftHom.down : ULiftHom.{1} (P.obj ⟨op T⟩) ⥤ P.obj ⟨op T⟩)
    let K := inclFibre (F := V) T g ⋙ (k.app ⟨op T⟩).toFunctor ⋙
      (ULiftHom.down : ULiftHom.{1} (Q.obj ⟨op T⟩) ⥤ Q.obj ⟨op T⟩)
    ((i ≫ A.whiskerLeft e) ≫ A.whiskerLeft (liftStrongTrans.{1} R) ≅
      r ≫ (j ≫ A.whiskerLeft k)) →
    Nonempty (J ⋙ (R.app ⟨op T⟩).toFunctor ≅ (r.app ⟨op (Over.mk g)⟩).toFunctor ⋙ K) := by
  intro A J K h
  have h₁ : (i.app ⟨op (Over.mk g)⟩).toFunctor = inclFibre (F := U) T g := hi.1 (Over.mk g)
  have h₂ : (j.app ⟨op (Over.mk g)⟩).toFunctor = inclFibre (F := V) T g := hj.1 (Over.mk g)
  unfold J K
  rw [← h₁, ← h₂]
  let c := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp h ⟨op (Over.mk g)⟩)
  exact ⟨Functor.isoWhiskerRight c
    (ULiftHom.down : ULiftHom.{1} (Q.obj ⟨op T⟩) ⥤ Q.obj ⟨op T⟩)⟩

end HodgeAtoms.Stack
