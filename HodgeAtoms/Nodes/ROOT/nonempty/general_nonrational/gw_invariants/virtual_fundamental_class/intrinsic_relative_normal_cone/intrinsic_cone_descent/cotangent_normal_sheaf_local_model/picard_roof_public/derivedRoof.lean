module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isSignedTwoTermDualMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.goodTruncationArrowMapIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.chartDerivedComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.dualTruncation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.dualRestriction.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed

public section

open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false in
/-- The normalized derived roof on a chart, including the comparison of
the restricted global representative and the signed map. -/
theorem exists_normalChartDerivedRoof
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
    [HasSheafify (K.over V) AddCommGrpCat.{w}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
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
    {M G : SheafOfModules.{w} (ringCatSheaf (T.over V))} (dFl : M ⟶ G)
    (eFl : rFl.geometric.L ≅ K.overPullback (Type w) V)
    (hStruct :
      (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification rFl.geometric).hom.app T ≫
        (sheafCompose (K.over V) (forget CommRingCat.{w})).map rFl.structureMap =
      eFl.hom.app ((sheafCompose K (forget CommRingCat.{w})).obj T)) :
    let OU := T.over V
    let FlU := SheafOfModules.{w} (ringCatSheaf OU)
    let dualArrow := Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ FlU)).map dFl.op)
    let EtU := SheafOfModules.{w} (ringCatSheaf (R.over U))
    let restrictEt := (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).mapDerivedCategory
      (C₁ := SheafOfModules.{w} (ringCatSheaf R)) (C₂ := EtU)
    let dEt := (Sheaf.moduleDirectImage vSlice).map dFl
    let LU := restrictEt.obj L
    ∀ (chart : NormalChartTransitivityData dEt LU),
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
    let sliceModules := SheafOfModules.overFunctor.{w} (ringCatSheaf T) V
    let globalTrunc := (goodTruncationArrow _).obj Krep
    let truncKU : Arrow FlU := sliceModules.mapArrow.obj globalTrunc
    let dual := DerivedCategory.Q.obj ((cochainDoubleFunctor FlU 0).obj dualArrow)
    let F := cochainDoubleFunctor FlU 0 ⋙ DerivedCategory.Q
    let tFl := DerivedCategory.TStructure.t (C := FlU)
    let truncDual := tFl.truncGE 0 ⋙ tFl.truncLE 1
    ∀ (hRep : Krep = (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf T))).objPreimage chosenDual),
      (∀ θ : dual ⟶ Dslice.obj (op conormal), isSignedTwoTermDualMap U V R T vSlice dFl θ →
        IsIso ((DerivedCategory.homologyFunctor FlU 0).map θ) ∧
        IsIso ((DerivedCategory.homologyFunctor FlU 1).map θ)) →
      let dualComparison : chosenDual ≅ Dglobal.obj (op L) := by
          exact ((@ihom.adjunction _ _ _ pulledL
            ((derivedSheafMonoidalClosedData T).closed pulledL)).rightAdjointUniq
              (@ihom.adjunction _ _ _ pulledL
                ((derivedSheafMonoidalClosed T).some.closed pulledL))).app (𝟙_ _)
      let KUrep : CochainComplex FlU ℤ :=
          (sliceModules.mapHomologicalComplex (ComplexShape.up ℤ)).obj Krep
      let sliceTruncIso : truncKU ≅ (goodTruncationArrow FlU).obj KUrep :=
          goodTruncationArrowMapIso sliceModules Krep
      let KrepIso : DerivedCategory.Q.obj Krep ≅ Dglobal.obj (op L) :=
          eqToIso (congrArg (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf T))).obj hRep) ≪≫
            DerivedCategory.Q.objObjPreimageIso chosenDual ≪≫ dualComparison
      let KUrepIso : DerivedCategory.Q.obj KUrep ≅ KU :=
          (sliceModules.mapDerivedCategoryFactors (C₂ := FlU)).symm.app Krep ≪≫
            restrictFl.mapIso KrepIso
      ∃ (restriction : Dslice.obj (op LU) ≅ KU)
        (signedDual : dual ≅ truncDual.obj (Dslice.obj (op conormal))),
        isDerivedDualBaseChangeIso U V R T v rEt rFl vSlice square restrictionEt restrictionFl L restriction ∧
        isSignedTwoTermDualComparison U V R T vSlice dFl signedDual ∧
        let induced := signedDual.hom ≫ truncDual.map (Dslice.map conormalMap.op) ≫
          (truncDual.mapIso restriction).hom
        IsIso induced ∧
        ∃ (truncation : F.obj truncKU ≅ truncDual.obj KU)
          (W : Arrow FlU) (l : W ⟶ dualArrow) (r : W ⟶ truncKU),
          isGoodTruncationComparison KUrep KU KUrepIso truncKU sliceTruncIso truncation ∧
          IsIso (F.map l) ∧ IsIso (F.map r) ∧ F.map l ≫ induced = F.map r ≫ truncation.hom := by
  intro OU FlU dualArrow EtU restrictEt dEt LU chart conormal conormalMap mOU mcOU restrictFl
    Dglobal RHomSlice Dslice KU pulledL chosenDual sliceModules globalTrunc truncKU dual F tFl
    truncDual hRep hdual dualComparison KUrep sliceTruncIso KrepIso KUrepIso
  obtain ⟨restriction, hrestriction⟩ := exists_normalChartDualRestriction U V R T v rEt rFl
    vSlice square restrictionEt restrictionFl eFl hStruct L
  have hμ := isIso_normalChartDual_homology (R.over U) (T.over V) vSlice chart
  obtain ⟨signed, hs, hi, truncation, W, l, r, ht, hl, hr, heq⟩ :=
    exists_signed_dual_roof U V R T vSlice dFl LU conormalMap KU restriction KUrep
      KUrepIso truncKU sliceTruncIso hdual (fun i _ hi => hμ i hi)
  exact ⟨restriction, signed, hrestriction, hs, hi, truncation, W, l, r, ht, hl, hr, heq⟩

end HodgeAtoms.Stack
