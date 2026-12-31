module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_square1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_square1.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.goodTruncationArrowMapIso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.goodTruncationArrowMapIso

public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false

/-- The inverse of the local dual comparison satisfies the normalization
on representatives used for the conormal chart. -/
theorem chartSliceAlphaLoc_isDerivedDualBaseChangeIso
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {U : C} {V : D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
    (v : Sheaf.RingedToposMorphism R T)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{w}]
    [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U)))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V)))]
    (rEt : Sheaf.RingedToposMorphism R (R.over U))
    (rFl : Sheaf.RingedToposMorphism T (T.over V))
    (vA : Sheaf.RingedToposMorphism (R.over U) (T.over V))
    (sq : Sheaf.RingedToposMorphism.Iso (rEt.comp vA) (v.comp rFl))
    (eEt : rEt.geometric.L ≅ J.overPullback (Type w) U)
    (eFl : rFl.geometric.L ≅ K.overPullback (Type w) V)
    (hStructEt : (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification rEt.geometric).hom.app R ≫
        (sheafCompose (J.over U) (forget CommRingCat.{w})).map rEt.structureMap =
      eEt.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R))
    (hStructFl : (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification rFl.geometric).hom.app T ≫
        (sheafCompose (K.over V) (forget CommRingCat.{w})).map rFl.structureMap =
      eFl.hom.app ((sheafCompose K (forget CommRingCat.{w})).obj T))
    (X : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))) :
    letI := derived_monoidal_structure T
    letI := derived_monoidal_structure (T.over V)
    letI := derived_symmetric_monoidal_tensor T
    letI := derived_symmetric_monoidal_tensor (T.over V)
    letI := (derivedSheafMonoidalClosed T).some
    letI := (derivedSheafMonoidalClosed (T.over V)).some
    letI := (sliceModuleRestriction_exact (ringCatSheaf R) U).1.1
    letI := (sliceModuleRestriction_exact (ringCatSheaf R) U).1.2
    letI := (sliceModuleRestriction_exact (ringCatSheaf T) V).1.1
    letI := (sliceModuleRestriction_exact (ringCatSheaf T) V).1.2
    letI : (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).Additive :=
      { map_add := by intros; rfl }
    letI : (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V).Additive :=
      { map_add := by intros; rfl }
    letI : HasDerivedCategory.{w} (SheafOfModules.{w} ((ringCatSheaf R).over U)) :=
      inferInstanceAs (HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U))))
    letI : HasDerivedCategory.{w} (SheafOfModules.{w} ((ringCatSheaf T).over V)) :=
      inferInstanceAs (HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V))))
    let p := sliceProj_modulePullbackIso R U rEt eEt hStructEt
    let q := sliceProj_modulePullbackIso T V rFl eFl hStructFl
    isDerivedDualBaseChangeIso U V R T v rEt rFl vA sq p q X
      ((chartSliceAlphaLoc R T v U V rEt rFl vA sq eEt eFl hStructEt hStructFl).app (op X)).symm := by
  let := derived_monoidal_structure T
  let := derived_monoidal_structure (T.over V)
  let := derived_symmetric_monoidal_tensor T
  let := derived_symmetric_monoidal_tensor (T.over V)
  let := (derivedSheafMonoidalClosed T).some
  let := (derivedSheafMonoidalClosed (T.over V)).some
  let := (sliceModuleRestriction_exact (ringCatSheaf R) U).1.1
  let := (sliceModuleRestriction_exact (ringCatSheaf R) U).1.2
  let := (sliceModuleRestriction_exact (ringCatSheaf T) V).1.1
  let := (sliceModuleRestriction_exact (ringCatSheaf T) V).1.2
  let : (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).Additive :=
    { map_add := by intros; rfl }
  let : (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V).Additive :=
    { map_add := by intros; rfl }
  let : HasDerivedCategory.{w} (SheafOfModules.{w} ((ringCatSheaf R).over U)) :=
    inferInstanceAs (HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U))))
  let : HasDerivedCategory.{w} (SheafOfModules.{w} ((ringCatSheaf T).over V)) :=
    inferInstanceAs (HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V))))
  let p := sliceProj_modulePullbackIso R U rEt eEt hStructEt
  let q := sliceProj_modulePullbackIso T V rFl eFl hStructFl
  unfold isDerivedDualBaseChangeIso
  refine ⟨eFl, hStructFl, totalLeftPullback_exactIso R (R.over U) rEt _ p,
    totalLeftPullback_exactIso T (T.over V) rFl _ q, ?_, ?_, ?_⟩
  · exact fun M => totalLeftPullback_exactIso_app_Q R (R.over U) rEt _ p M
  · exact fun M => totalLeftPullback_exactIso_app_Q T (T.over V) rFl _ q M
  · rw [Iso.symm_inv, Iso.app_hom, chartSliceAlphaLoc_hom_app,
      (derivedDual_sliceComparison U V R T v rEt rFl vA sq ⟨p⟩ ⟨q⟩ eFl hStructFl).choose_spec X,
      Category.assoc]
    rfl

end HodgeAtoms.Stack
