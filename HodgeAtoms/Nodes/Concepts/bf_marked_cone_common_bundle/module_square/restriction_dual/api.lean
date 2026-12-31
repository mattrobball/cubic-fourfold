module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.goodTruncationArrowMapIso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.goodTruncationArrowMapIso
public section
open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
namespace HodgeAtoms.Stack
universe w

/-- In a normalized restriction the inverse dual comparison is the
monoidal dual comparison followed by precomposition with the sliced
pullback square. Both restriction functors retain their cochain formulas. -/
theorem markedRestrictionDual
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (U : C) (V : D)
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{w}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U)))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V)))]
    (v : Sheaf.RingedToposMorphism R T)
    (rEt : Sheaf.RingedToposMorphism R (R.over U))
    (rFl : Sheaf.RingedToposMorphism T (T.over V))
    (vSlice : Sheaf.RingedToposMorphism (R.over U) (T.over V))
    (square : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp rEt vSlice) (Sheaf.RingedToposMorphism.comp v rFl))
    (restrictionEt : Sheaf.modulePullback R (R.over U) rEt ≅
      SheafOfModules.overFunctor (ringCatSheaf R) U)
    (restrictionFl : Sheaf.modulePullback T (T.over V) rFl ≅
      SheafOfModules.overFunctor (ringCatSheaf T) V)
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U)]
    [(SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).Additive]
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V)]
    [(SheafOfModules.overFunctor.{w} (ringCatSheaf T) V).Additive]
    (L : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))) :
    letI := derived_monoidal_structure T
    letI := derived_monoidal_structure (T.over V)
    letI := (derivedSheafMonoidalClosed T).some
    letI := (derivedSheafMonoidalClosed (T.over V)).some
    let Dglobal : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)))ᵒᵖ ⥤
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T)) :=
      (Sheaf.ringedToposTotalLeftPullback R T v).op ⋙ (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    let Dslice : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U))))ᵒᵖ ⥤
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V))) :=
      (Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) vSlice).op ⋙
        (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    let restrictEt := (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).mapDerivedCategory
      (C₁ := SheafOfModules.{w} (ringCatSheaf R))
      (C₂ := SheafOfModules.{w} (ringCatSheaf (R.over U)))
    let restrictFl := (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V).mapDerivedCategory
      (C₁ := SheafOfModules.{w} (ringCatSheaf T))
      (C₂ := SheafOfModules.{w} (ringCatSheaf (T.over V)))
    ∀ (restriction : Dslice.obj (op (restrictEt.obj L)) ≅ restrictFl.obj (Dglobal.obj (op L))),
    isDerivedDualBaseChangeIso U V R T v rEt rFl vSlice square restrictionEt restrictionFl L restriction →
    let resEt := Sheaf.ringedToposTotalLeftPullback R (R.over U) rEt
    let resFl := Sheaf.ringedToposTotalLeftPullback T (T.over V) rFl
    letI : resFl.Monoidal := (Sheaf.pullback_symmetric_monoidal T (T.over V) rFl).toMonoidal
    let W := Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) vSlice
    let b := ringedToposDerivedPullbackSquareIso rEt rFl v vSlice square
    let pullEt := Sheaf.modulePullback R (R.over U) rEt
    let pullFl := Sheaf.modulePullback T (T.over V) rFl
    let overEt := SheafOfModules.overFunctor.{w} (ringCatSheaf R) U
    let overFl := SheafOfModules.overFunctor.{w} (ringCatSheaf T) V
    letI : pullEt.Additive :=
      (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R (R.over U) rEt).choose
    letI : pullFl.Additive :=
      (Sheaf.modulePullback_preserves_kflat_and_quasi_iso T (T.over V) rFl).choose
    let cochainEt := NatIso.mapHomologicalComplex restrictionEt (ComplexShape.up ℤ)
    let cochainFl := NatIso.mapHomologicalComplex restrictionFl (ComplexShape.up ℤ)
    ∃ (eResEt : resEt ≅ restrictEt) (eResFl : resFl ≅ restrictFl),
      (∀ A : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ,
        eResEt.hom.app (DerivedCategory.Q.obj A) ≫ (overEt.mapDerivedCategoryFactors (C₂ := (SheafOfModules.{w} (ringCatSheaf (R.over U))))).hom.app A =
          (Sheaf.ringedToposPullbackCochainComparison R (R.over U) rEt).app A ≫
            (DerivedCategory.Q (C := (SheafOfModules.{w} (ringCatSheaf (R.over U))))).map (cochainEt.hom.app A)) ∧
      (∀ A : CochainComplex (SheafOfModules.{w} (ringCatSheaf T)) ℤ,
        eResFl.hom.app (DerivedCategory.Q.obj A) ≫ (overFl.mapDerivedCategoryFactors (C₂ := (SheafOfModules.{w} (ringCatSheaf (T.over V))))).hom.app A =
          (Sheaf.ringedToposPullbackCochainComparison T (T.over V) rFl).app A ≫
            (DerivedCategory.Q (C := (SheafOfModules.{w} (ringCatSheaf (T.over V))))).map (cochainFl.hom.app A)) ∧
      restriction.inv = eResFl.inv.app (Dglobal.obj (op L)) ≫
        monoidalInternalDualComparison resFl ((Sheaf.ringedToposTotalLeftPullback R T v).obj L) ≫
          (pre (W.map (eResEt.inv.app L) ≫ b.inv.app L)).app (𝟙_ _) := by
  intro Dglobal Dslice restrictEt restrictFl restriction h
  obtain ⟨a, ha, i, j, hi, hj, hr⟩ := h
  intro resEt resFl W b pullEt pullFl overEt overFl cochainEt cochainFl
  refine ⟨i,j,hi,hj,?_⟩
  have he := (derivedDual_sliceComparison U V R T v rEt rFl vSlice square
    ⟨restrictionEt⟩ ⟨restrictionFl⟩ a ha).choose_spec L
  letI := derived_monoidal_structure T
  letI := derived_monoidal_structure (T.over V)
  letI := (derivedSheafMonoidalClosed T).some
  letI := (derivedSheafMonoidalClosed (T.over V)).some
  letI : resFl.Monoidal := (Sheaf.pullback_symmetric_monoidal T (T.over V) rFl).toMonoidal
  rw [hr, he, Category.assoc (monoidalInternalDualComparison resFl _),
    MonoidalClosed.pre_map, NatTrans.comp_app]
  rfl

end HodgeAtoms.Stack
