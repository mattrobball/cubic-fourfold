module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_square1
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_square1

public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false

/-- Explicit formula for the components of `chartSliceAlphaLoc` in explicit
`ihom` and `pre` form. -/
theorem chartSliceAlphaLoc_hom_app
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {U : C} {V : D}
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
    let L := Sheaf.ringedToposTotalLeftPullback R T v
    let resFl := Sheaf.ringedToposTotalLeftPullback T (T.over V) rFl
    letI : resFl.Braided := Sheaf.pullback_symmetric_monoidal T (T.over V) rFl
    let aFl := totalLeftPullback_exactIso T (T.over V) rFl
      (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V)
      (sliceProj_modulePullbackIso T V rFl eFl hStructFl)
    let aEt := totalLeftPullback_exactIso R (R.over U) rEt
      (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U)
      (sliceProj_modulePullbackIso R U rEt eEt hStructEt)
    let b1 := ringedToposDerivedPullbackSquareIso rEt rFl v vA sq
    let LvA := Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) vA
    (chartSliceAlphaLoc R T v U V rEt rFl vA sq eEt eFl hStructEt hStructFl).hom.app (op X) =
      aFl.inv.app ((ihom (L.obj X)).obj (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf T))))) ≫
        monoidalInternalDualComparison resFl (L.obj X) ≫
        (MonoidalClosed.pre (b1.inv.app X)).app
          (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf (T.over V))))) ≫
        (MonoidalClosed.pre (LvA.map (aEt.inv.app X))).app
          (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf (T.over V))))) := by
  have hmap :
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
      let Dglob := (Sheaf.ringedToposTotalLeftPullback R T v).op ⋙
        (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
      let L := Sheaf.ringedToposTotalLeftPullback R T v
      let resFl := Sheaf.ringedToposTotalLeftPullback T (T.over V) rFl
      letI : resFl.Braided := Sheaf.pullback_symmetric_monoidal T (T.over V) rFl
      let resEt := Sheaf.ringedToposTotalLeftPullback R (R.over U) rEt
      let dualSlice := (MonoidalClosed.internalHom.flip).obj
        (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf (T.over V)))))
      let aFl := totalLeftPullback_exactIso T (T.over V) rFl
        (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V)
        (sliceProj_modulePullbackIso T V rFl eFl hStructFl)
      let aEt := totalLeftPullback_exactIso R (R.over U) rEt
        (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U)
        (sliceProj_modulePullbackIso R U rEt eEt hStructEt)
      let b1 := ringedToposDerivedPullbackSquareIso rEt rFl v vA sq
      (chartSliceAlphaLoc R T v U V rEt rFl vA sq eEt eFl hStructEt hStructFl).hom.app (op X) =
        aFl.inv.app (Dglob.obj (op X)) ≫
          monoidalInternalDualComparison resFl (L.obj X) ≫
          dualSlice.map (b1.inv.app X).op ≫
          (chartDslice (R.over U) (T.over V) vA).map (aEt.inv.app X).op := by
    unfold chartSliceAlphaLoc chartDslice
    simp only [Iso.trans_hom, NatTrans.comp_app, Category.assoc]
    rw [(derivedDual_sliceComparison U V R T v rEt rFl vA sq
      ⟨sliceProj_modulePullbackIso R U rEt eEt hStructEt⟩
      ⟨sliceProj_modulePullbackIso T V rFl eFl hStructFl⟩ eFl hStructFl).choose_spec X]
    simp
  exact hmap

end HodgeAtoms.Stack
