module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.alphaLoc.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.sliceNormalized.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.base_change_natural.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isNormalizedSliceRestriction.unique

public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false

/-- The normalized comparison used for conormal maps is the inverse of
the local comparison for the given chart square. -/
theorem isDerivedDualBaseChangeIso_eq_chartSliceAlphaLoc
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
    (ρ : Sheaf.modulePullback R (R.over U) rEt ≅ SheafOfModules.overFunctor (ringCatSheaf R) U)
    (σ : Sheaf.modulePullback T (T.over V) rFl ≅ SheafOfModules.overFunctor (ringCatSheaf T) V)
    (hρ : isNormalizedSliceRestriction R U rEt eEt ρ)
    (hσ : isNormalizedSliceRestriction T V rFl eFl σ)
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
    ∀ r, isDerivedDualBaseChangeIso U V R T v rEt rFl vA sq ρ σ X r →
      r = ((chartSliceAlphaLoc R T v U V rEt rFl vA sq eEt eFl hStructEt hStructFl).app (op X)).symm := by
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
  intro r hr
  have hp := isNormalizedSliceRestriction_unique R U rEt eEt ρ _ hρ
    (sliceProj_modulePullbackIso_normalized R U rEt eEt hStructEt)
  have hq := isNormalizedSliceRestriction_unique T V rFl eFl σ _ hσ
    (sliceProj_modulePullbackIso_normalized T V rFl eFl hStructFl)
  subst ρ σ
  have h := isDerivedDualBaseChangeIso_naturality U V R T v rEt rFl vA sq _ _ (𝟙 X)
    r hr _ (chartSliceAlphaLoc_isDerivedDualBaseChangeIso R T v rEt rFl vA sq
      eEt eFl hStructEt hStructFl X)
  apply Iso.ext
  let Dglobal : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)))ᵒᵖ ⥤
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T)) :=
      (Sheaf.ringedToposTotalLeftPullback R T v).op ⋙ (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
  let Dslice : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U))))ᵒᵖ ⥤
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V))) :=
      (Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) vA).op ⋙
        (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
  let restrictEt := (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).mapDerivedCategory
      (C₁ := SheafOfModules.{w} (ringCatSheaf R))
      (C₂ := SheafOfModules.{w} (ringCatSheaf (R.over U)))
  let restrictFl := (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V).mapDerivedCategory
      (C₁ := SheafOfModules.{w} (ringCatSheaf T))
      (C₂ := SheafOfModules.{w} (ringCatSheaf (T.over V)))
  rw [restrictEt.map_id, op_id, Dslice.map_id, op_id, Dglobal.map_id, restrictFl.map_id,
      Category.id_comp, Category.comp_id] at h
  exact h.symm

end HodgeAtoms.Stack
