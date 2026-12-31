module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_transition_morphisms
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_transition_morphisms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.geometric_iso_from_inverse_image
import Mathlib.CategoryTheory.Sites.Continuous
import Mathlib.CategoryTheory.Sites.Over
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.IteratedSlice

public noncomputable section

open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open Sheaf.RingedToposMorphism (underlyingInverseImageIdentification)

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false

/-- The underlying sheaf map of `sliceProjectionStd R U` matches the inverse-image
identification `sliceProjectionStd_geometric_L`. -/
theorem sliceProjectionStd_struct_underlying
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    (R : Sheaf J CommRingCat.{w}) (U : C) :
    (underlyingInverseImageIdentification (sliceProjectionStd R U).geometric).hom.app R ≫
      (sheafCompose (J.over U) (forget CommRingCat.{w})).map
        (sliceProjectionStd R U).structureMap =
      (eqToIso (sliceProjectionStd_geometric_L R U)).hom.app
        ((sheafCompose J (forget CommRingCat.{w})).obj R) :=
  continuousPushforwardRingedMorphism_struct_underlying (K := J.over U)
    (F := Over.forget U) R

section IteratedSliceRingedMorphisms

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
  {U U' : C} (a : U' ⟶ U) (R : Sheaf J CommRingCat.{w})

/-- The ringed-topos morphism between the iterated slice and the slice induced by
`Over.iteratedSliceBackward`. -/
noncomputable def iteratedSliceBackwardRingedMorphism :
    Sheaf.RingedToposMorphism ((R.over U).over (Over.mk a)) (R.over U') := by
  haveI hc : (Over.mk a).iteratedSliceBackward.IsContinuous (J.over U')
      ((J.over U).over (Over.mk a)) :=
    inferInstanceAs ((Over.mk a).iteratedSliceBackward.IsContinuous
      (J.over (Over.mk a).left) ((J.over U).over (Over.mk a)))
  haveI hcc : (Over.mk a).iteratedSliceBackward.IsCocontinuous (J.over U')
      ((J.over U).over (Over.mk a)) :=
    inferInstanceAs ((Over.mk a).iteratedSliceBackward.IsCocontinuous
      (J.over (Over.mk a).left) ((J.over U).over (Over.mk a)))
  exact continuousPushforwardRingedMorphism (F := Over.iteratedSliceBackward (Over.mk a))
    ((R.over U).over (Over.mk a))

/-- Canonical module-pullback identification for `iteratedSliceBackwardRingedMorphism`:
pulling back along the backward iterated-slice morphism is the transport of modules
along the backward iterated-slice functor. -/
noncomputable def iteratedSliceBackwardRingedMorphism_modulePullbackIso
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    {U U' : C} (a : U' ⟶ U) (R : Sheaf J CommRingCat.{w})
    [HasWeakSheafify (J.over U') AddCommGrpCat.{w}]
    [(J.over U').WEqualsLocallyBijective AddCommGrpCat.{w}] :
    Sheaf.modulePullback ((R.over U).over (Over.mk a)) (R.over U')
        (iteratedSliceBackwardRingedMorphism a R) ≅
      Stacks.SheafOfModules.sliceBackward (ringCatSheaf R) a := by
  haveI hc : (Over.mk a).iteratedSliceBackward.IsContinuous (J.over U')
      ((J.over U).over (Over.mk a)) :=
    inferInstanceAs ((Over.mk a).iteratedSliceBackward.IsContinuous
      (J.over (Over.mk a).left) ((J.over U).over (Over.mk a)))
  haveI hcc : (Over.mk a).iteratedSliceBackward.IsCocontinuous (J.over U')
      ((J.over U).over (Over.mk a)) :=
    inferInstanceAs ((Over.mk a).iteratedSliceBackward.IsCocontinuous
      (J.over (Over.mk a).left) ((J.over U).over (Over.mk a)))
  exact continuousPushforwardRingedMorphism_modulePullbackIso
    (F := Over.iteratedSliceBackward (Over.mk a))
    (R := (R.over U).over (Over.mk a))

/-- `sliceMapRingedMorphism` factors through the iterated slice. -/
noncomputable def sliceMapRingedMorphism_factor_iso :
    Sheaf.RingedToposMorphism.Iso (sliceMapRingedMorphism R a)
      ((sliceProjectionStd (R.over U) (Over.mk a)).comp
        (iteratedSliceBackwardRingedMorphism a R)) := by
  haveI hc : (Over.mk a).iteratedSliceBackward.IsContinuous (J.over U')
      ((J.over U).over (Over.mk a)) :=
    inferInstanceAs ((Over.mk a).iteratedSliceBackward.IsContinuous
      (J.over (Over.mk a).left) ((J.over U).over (Over.mk a)))
  haveI hcc : (Over.mk a).iteratedSliceBackward.IsCocontinuous (J.over U')
      ((J.over U).over (Over.mk a)) :=
    inferInstanceAs ((Over.mk a).iteratedSliceBackward.IsCocontinuous
      (J.over (Over.mk a).left) ((J.over U).over (Over.mk a)))
  let aIso : (sliceMapRingedMorphism R a).geometric.L ≅
      ((sliceProjectionStd (R.over U) (Over.mk a)).comp
        (iteratedSliceBackwardRingedMorphism a R)).geometric.L :=
    (Functor.sheafPushforwardContinuousComp (Over.iteratedSliceBackward (Over.mk a))
      (Over.forget (Over.mk a)) (Type w) (J.over U')
      ((J.over U).over (Over.mk a)) (J.over U)).symm
  refine ⟨Sheaf.RingedToposMorphism.geometricIsoFromInverseImage aIso, ?_⟩
  apply (sheafCompose (J.over U') (forget CommRingCat.{w})).map_injective
  ext V x
  rfl

end IteratedSliceRingedMorphisms

end HodgeAtoms.Stack
