module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardDerivedSlice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isSignedTwoTermDualMap.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardDerivedSlice

public noncomputable section
open CategoryTheory Opposite Limits MonoidalCategory MonoidalClosed Bicategory
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false in
/-- Before imposing the upper truncation, the chart map is the signed
cochain dual followed by the dual conormal map and base change, projected
to the nonnegative truncation. -/
theorem isNormalChartDualMap_untruncated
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
    (L : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)))
    (Krep : CochainComplex (SheafOfModules.{w} (ringCatSheaf T)) ℤ)
    {M G : SheafOfModules.{w} (ringCatSheaf (T.over V))} (dFl : M ⟶ G) :
    let FlU := SheafOfModules.{w} (ringCatSheaf (T.over V))
    let EtU := SheafOfModules.{w} (ringCatSheaf (R.over U))
    let restrictEt := (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).mapDerivedCategory
      (C₁ := SheafOfModules.{w} (ringCatSheaf R)) (C₂ := EtU)
    let dEt := (Sheaf.moduleDirectImage vSlice).map dFl
    let twoTerm := cochainDoubleFunctor FlU 0 ⋙ (DerivedCategory.Q (C := FlU))
    let dualArrow := Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ FlU)).map dFl.op)
    ∀ (φ : twoTerm.obj dualArrow ⟶ twoTerm.obj
      ((SheafOfModules.overFunctor.{w} (ringCatSheaf T) V).mapArrow.obj
        ((goodTruncationArrow _).obj Krep)))
      (chart : NormalChartTransitivityData dEt (restrictEt.obj L)),
    isNormalChartDualMap U V R T v rEt rFl vSlice square restrictionEt restrictionFl
      L Krep dFl φ chart →
    let LU := restrictEt.obj L
    let conormal := DerivedCategory.Q.obj ((cochainDoubleFunctor EtU (-1)).obj (Arrow.mk dEt))
    let conormalMap := chart.conormalMap
    let mOU := derived_monoidal_structure (T.over V)
    let mcOU := (derivedSheafMonoidalClosed (T.over V)).some
    letI := derived_monoidal_structure T
    letI := mOU
    letI := (derivedSheafMonoidalClosed T).some
    letI := mcOU
    let restrictFl := (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V).mapDerivedCategory
      (C₁ := SheafOfModules.{w} (ringCatSheaf T))
      (C₂ := FlU)
    let Dglobal : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)))ᵒᵖ ⥤
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T)) :=
      (Sheaf.ringedToposTotalLeftPullback R T v).op ⋙ (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    let RHomSlice : (DerivedCategory.{w} FlU)ᵒᵖ ⥤ DerivedCategory.{w} FlU :=
      (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    let Dslice : (DerivedCategory.{w} EtU)ᵒᵖ ⥤ DerivedCategory.{w} FlU :=
      (Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) vSlice).op ⋙ RHomSlice
    let KU := restrictFl.obj (Dglobal.obj (op L))
    let pulledL := (Sheaf.ringedToposTotalLeftPullback R T v).obj L
    let chosenDual : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T)) :=
      (@ihom _ _ _ pulledL ((derivedSheafMonoidalClosedData T).closed pulledL)).obj (𝟙_ _)
    let dualComparison : chosenDual ≅ Dglobal.obj (op L) := by
      exact ((@ihom.adjunction _ _ _ pulledL
        ((derivedSheafMonoidalClosedData T).closed pulledL)).rightAdjointUniq
          (@ihom.adjunction _ _ _ pulledL
            ((derivedSheafMonoidalClosed T).some.closed pulledL))).app (𝟙_ _)
    let tFl := DerivedCategory.TStructure.t (C := FlU)
    let truncDual := tFl.truncGE 0 ⋙ tFl.truncLE 1
    let dual := DerivedCategory.Q.obj ((cochainDoubleFunctor FlU 0).obj dualArrow)
    let sliceModules := SheafOfModules.overFunctor.{w} (ringCatSheaf T) V
    let truncKU : Arrow FlU := sliceModules.mapArrow.obj ((goodTruncationArrow _).obj Krep)
    let KUrep : CochainComplex FlU ℤ :=
      (sliceModules.mapHomologicalComplex (ComplexShape.up ℤ)).obj Krep
    let sliceTruncIso : truncKU ≅ (goodTruncationArrow FlU).obj KUrep :=
      goodTruncationArrowMapIso sliceModules Krep
    ∃ hRep : Krep = (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf T))).objPreimage
        chosenDual,
    let KrepIso : DerivedCategory.Q.obj Krep ≅ Dglobal.obj (op L) :=
      eqToIso (congrArg (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf T))).obj hRep) ≪≫
        DerivedCategory.Q.objObjPreimageIso chosenDual ≪≫ dualComparison
    let KUrepIso : DerivedCategory.Q.obj KUrep ≅ KU :=
      (sliceModules.mapDerivedCategoryFactors (C₂ := FlU)).symm.app Krep ≪≫
        restrictFl.mapIso KrepIso
    ∃ (restriction : Dslice.obj (op LU) ≅ KU)
      (θ : dual ⟶ Dslice.obj (op conormal))
      (truncation : twoTerm.obj truncKU ≅ truncDual.obj KU),
      isDerivedDualBaseChangeIso U V R T v rEt rFl vSlice square restrictionEt restrictionFl L
        restriction ∧
      isSignedTwoTermDualMap U V R T vSlice dFl θ ∧
      isGoodTruncationComparison KUrep KU KUrepIso truncKU sliceTruncIso truncation ∧
      φ ≫ truncation.hom ≫ (tFl.truncLEι 1).app ((tFl.truncGE 0).obj KU) =
        (θ ≫ Dslice.map conormalMap.op ≫ restriction.hom) ≫ (tFl.truncGEπ 0).app KU := by
  intro FlU EtU restrictEt dEt twoTerm dualArrow φ chart h LU conormal conormalMap mOU mcOU
    restrictFl Dglobal RHomSlice Dslice KU pulledL chosenDual dualComparison tFl truncDual dual
    sliceModules truncKU KUrep sliceTruncIso
  unfold isNormalChartDualMap at h
  obtain ⟨hRep, restriction, signedDual, truncation, hr, hs, ht, he⟩ := h
  obtain ⟨δ, θ, hδ, hθ, hsθ⟩ :=
    isSignedTwoTermDualComparison_exists_map U V R T vSlice dFl signedDual hs
  refine ⟨hRep, restriction, θ, truncation, hr, hsθ, ht, ?_⟩
  let f := θ ≫ Dslice.map conormalMap.op ≫ restriction.hom
  have hf : φ ≫ truncation.hom = δ ≫ truncDual.map f := by
    dsimp only [f]
    rw [he, hθ, Category.assoc, truncDual.map_comp, truncDual.map_comp]
    rfl
  rw [← Category.assoc, hf, Category.assoc]
  change δ ≫ (tFl.truncLE 1).map ((tFl.truncGE 0).map f) ≫ _ = f ≫ _
  rw [(tFl.truncLEι 1).naturality, ← Category.assoc, hδ]
  exact ((tFl.truncGEπ 0).naturality f).symm

end HodgeAtoms.Stack
