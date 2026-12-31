module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.section_descent.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.projected_section.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.section_realization.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.existsMatchingMap.api
public section

set_option autoImplicit false
set_option synthInstance.maxSize 512

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans ZeroObject

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false in
/-- A section factors through the projected class on the slice and
the normalized restriction of the global dual. -/
def MarkedSectionFactor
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
    [∀ W : Over V, HasWeakSheafify ((K.over V).over W) (Type w)]
    [∀ W : Over V, ((K.over V).over W).WEqualsLocallyBijective (Type w)]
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
    [(Sheaf.modulePullback (R.over U) (T.over V) vSlice).Additive]
    (L' : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)))
    (M : SheafOfModules.{w} (ringCatSheaf (T.over V)))
    (D₁ : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)))ᵒᵖ ⥤
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))) :
    letI := derived_monoidal_structure T
    let F := Sheaf.ringedToposTotalLeftPullback R T v
    let c := derivedSheafMonoidalClosedData T
    let c' := (derivedSheafMonoidalClosed T).some
    let j := monoidalClosedIhomFlipUnitIsoChange c c'
    ∀ hD : D₁ = F.op ⋙ (@MonoidalClosed.internalHom _ _ _ c).flip.obj (𝟙_ _),
    let Q := D₁.obj (op L')
    ∀ (z : SheafOfModules.dual M ⟶ (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V).obj
      ((DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf T)) 1).obj Q)),
    let FlU := SheafOfModules.{w} (ringCatSheaf (T.over V))
    let EtU := SheafOfModules.{w} (ringCatSheaf (R.over U))
    let restrictEt := (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).mapDerivedCategory
      (C₁ := SheafOfModules.{w} (ringCatSheaf R)) (C₂ := EtU)
    ∀ x : restrictEt.obj L' ⟶ (DerivedCategory.singleFunctor EtU (-1)).obj
        ((Sheaf.moduleDirectImage vSlice).obj M), Prop := by
  intro F c c' j hD Q z FlU EtU restrictEt x
  letI := derived_monoidal_structure T
  exact (
    let H := DerivedCategory.homologyFunctor FlU 1
    let W := Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) vSlice
    let P := Sheaf.modulePullback (R.over U) (T.over V) vSlice
    let α := Sheaf.ringedToposPullbackCochainComparison (R.over U) (T.over V) vSlice
    let N := (Sheaf.moduleDirectImage vSlice).obj M
    letI := derived_monoidal_structure T
    letI := derived_monoidal_structure (T.over V)
    letI := (derivedSheafMonoidalClosed T).some
    letI := (derivedSheafMonoidalClosed (T.over V)).some
    let sliceModules : SheafOfModules.{w} (ringCatSheaf T) ⥤ FlU :=
      SheafOfModules.overFunctor.{w} (ringCatSheaf T) V
    let restrictFl := sliceModules.mapDerivedCategory
      (C₁ := SheafOfModules.{w} (ringCatSheaf T)) (C₂ := FlU)
    let Dglobal : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)))ᵒᵖ ⥤
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T)) :=
      (Sheaf.ringedToposTotalLeftPullback R T v).op ⋙ (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    let Dslice : (DerivedCategory.{w} EtU)ᵒᵖ ⥤ DerivedCategory.{w} FlU :=
      (Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) vSlice).op ⋙
        (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    ∃ (r : Dslice.obj (op (restrictEt.obj L')) ≅ restrictFl.obj (Dglobal.obj (op L')))
      (a : SheafOfModules.dual M ⟶ H.obj (Dslice.obj (op (restrictEt.obj L')))),
      isDerivedDualBaseChangeIso U V R T v rEt rFl vSlice square restrictionEt restrictionFl L' r ∧
      MarkedProjectedSection vSlice
        (W.map x ≫ derivedSingleCochainComparison P W α (-1) N ≫
          (DerivedCategory.singleFunctor FlU (-1)).map
            ((Sheaf.modulePullbackDirectImageCounit (R.over U) (T.over V) vSlice).app M)) a ∧
      z = a ≫ H.map (r.hom ≫ restrictFl.map (j.inv.app (op (F.obj L')) ≫ (eqToIso hD).inv.app (op L'))) ≫
          (sliceModules.mapDerivedCategoryCompHomologyFunctorIso 1).hom.app Q)

set_option backward.isDefEq.respectTransparency false in
/-- Retain the intrinsic normalization of the projection when factoring
a section supplied by matching transitivity data. -/
theorem markedSectionFactorOfMatch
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
    [∀ W : Over V, HasWeakSheafify ((K.over V).over W) (Type w)]
    [∀ W : Over V, ((K.over V).over W).WEqualsLocallyBijective (Type w)]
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
    [(Sheaf.modulePullback (R.over U) (T.over V) vSlice).Additive]
    (L : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)))
    {M G : SheafOfModules.{w} (ringCatSheaf (T.over V))} (dFl : M ⟶ G)
    {L' : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))} (d : L' ⟶ L)
    (D₁ : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)))ᵒᵖ ⥤
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))) :
    letI := derived_monoidal_structure T
    let F := Sheaf.ringedToposTotalLeftPullback R T v
    let c := derivedSheafMonoidalClosedData T
    let c' := (derivedSheafMonoidalClosed T).some
    let j := monoidalClosedIhomFlipUnitIsoChange c c'
    ∀ hD : D₁ = F.op ⋙ (@MonoidalClosed.internalHom _ _ _ c).flip.obj (𝟙_ _),
    let Q := D₁.obj (op L')
    ∀ (z : SheafOfModules.dual M ⟶ (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V).obj
      ((DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf T)) 1).obj Q)),
    let FlU := SheafOfModules.{w} (ringCatSheaf (T.over V))
    let EtU := SheafOfModules.{w} (ringCatSheaf (R.over U))
    let restrictEt := (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).mapDerivedCategory
      (C₁ := SheafOfModules.{w} (ringCatSheaf R)) (C₂ := EtU)
    let dEt := (Sheaf.moduleDirectImage vSlice).map dFl
    let LU := restrictEt.obj L
    let N := (Sheaf.moduleDirectImage vSlice).obj M
    ∀ {ChartMap : Type w} (normalize : ChartMap → Prop)
      (good : (LU ⟶ (DerivedCategory.singleFunctor EtU (-1)).obj N) → Prop),
    (∀ μ, normalize μ → ∀ chart : NormalChartTransitivityData dEt LU,
      HEq μ chart.conormalMap → good (chart.etaleIso.hom ≫ chart.immersionMap ≫
        conormalTruncationMap chart.conormalTruncIso)) →
    NormalChartTransitivityData.existsMatchingMap
      (markedSignedSectionMap U V R T v rEt rFl vSlice square restrictionEt restrictionFl
        L dFl (D₁.map d.op) z) normalize →
    ∃ x, good x ∧ MarkedSectionFactor U V R T v rEt rFl vSlice square restrictionEt restrictionFl
      L' M D₁ hD z (restrictEt.map d ≫ x) := by
  intro F c c' j hD Q z FlU EtU restrictEt dEt LU N ChartMap normalize good hn hm
  obtain ⟨chart, μ, hμ, he, hs⟩ := (NormalChartTransitivityData.existsMatchingMap_iff _ _).mp hm
  refine ⟨_, hn μ hμ chart he, ?_⟩
  unfold MarkedSectionFactor
  exact markedSectionRealization U V R T v rEt rFl vSlice square restrictionEt restrictionFl
    L dFl d D₁ hD z chart hs

end HodgeAtoms.Stack
