module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.section_descent.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.projected_section.api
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
/-- Factor the actual chart map through a projected section of the
restricted original cotangent object and the normalized dual restriction. -/
theorem markedSectionRealization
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
    ∀ chart : NormalChartTransitivityData dEt LU,
    markedSignedSectionMap U V R T v rEt rFl vSlice square restrictionEt restrictionFl
      L dFl (D₁.map d.op) z chart →
    let H := DerivedCategory.homologyFunctor FlU 1
    let W := Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) vSlice
    let P := Sheaf.modulePullback (R.over U) (T.over V) vSlice
    let α := Sheaf.ringedToposPullbackCochainComparison (R.over U) (T.over V) vSlice
    let N := (Sheaf.moduleDirectImage vSlice).obj M
    let x := restrictEt.map d ≫ chart.etaleIso.hom ≫ chart.immersionMap ≫
      conormalTruncationMap chart.conormalTruncIso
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
          (sliceModules.mapDerivedCategoryCompHomologyFunctorIso 1).hom.app Q := by
  intro F c c' j hD Q z FlU EtU restrictEt dEt LU chart h H W P α N x
    sliceModules restrictFl Dglobal Dslice
  obtain ⟨r,θ,hr,hθ,hz⟩ := markedSectionDescent U V R T v rEt rFl vSlice square
    restrictionEt restrictionFl L dFl d D₁ hD z chart h
  refine ⟨r,_,hr,?_,hz⟩
  have hh := markedSectionOfSigned U V R T vSlice (0 : M ⟶ (0 : FlU)) (isZero_zero FlU)
    (restrictEt.map d ≫ chart.etaleIso.hom) chart.immersionMap chart.conormalTruncIso θ hθ
  simp only [Category.assoc] at hh
  unfold x
  simp only [Category.assoc]
  exact hh

end HodgeAtoms.Stack
