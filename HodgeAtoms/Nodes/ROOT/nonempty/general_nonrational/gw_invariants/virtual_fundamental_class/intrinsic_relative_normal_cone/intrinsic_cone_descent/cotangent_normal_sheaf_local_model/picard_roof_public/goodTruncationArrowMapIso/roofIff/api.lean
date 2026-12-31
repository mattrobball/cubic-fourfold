module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.goodTruncationArrowMapIso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.goodTruncationArrowMapIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false in
/-- The Picard roof condition unfolds to its components: the derived roof data
with the characterized chart, signed dual and base-change comparisons and the
scalar Picard factorizations. -/
theorem normalChartPicardRoof_iff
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
    (L : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)))
    (Krep : CochainComplex (SheafOfModules.{w} (ringCatSheaf T)) ℤ)
    {M G : SheafOfModules.{w} (ringCatSheaf (T.over V))} (dFl : M ⟶ G)
    (dualArrow : Arrow (SheafOfModules.{w} (ringCatSheaf (T.over V)))) :
    let OU := T.over V
    let forget := SheafOfModules.toSheaf (ringCatSheaf OU)
    let ad := forget.mapArrow.obj dualArrow
    let Qdual := abelianQuotientStack (K.over V) ad.left ad.right ad.hom
    let forgetGlobal := SheafOfModules.toSheaf (ringCatSheaf T)
    let additiveComplex := (forgetGlobal.mapHomologicalComplex (ComplexShape.up ℤ)).obj Krep
    let PicRestriction := (Over.forget V).op.toPseudofunctor.comp (picardStackOfComplex K additiveComplex)
    let EtU := SheafOfModules.{w} (ringCatSheaf (R.over U))
    let restrictEt := (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).mapDerivedCategory
      (C₁ := SheafOfModules.{w} (ringCatSheaf R)) (C₂ := EtU)
    let dEt := (Sheaf.moduleDirectImage vSlice).map dFl
    let LU := restrictEt.obj L
    ∀ (restrictedLinear : StructureSheafLinearPicardStack (K.over V) OU PicRestriction)
      (comparison : Qdual ⟶ PicRestriction)
      (chart : NormalChartTransitivityData dEt LU),
      normalChartPicardRoof U V R T v rEt rFl vSlice square restrictionEt restrictionFl
        L Krep dFl dualArrow restrictedLinear comparison chart ↔
        let conormal := DerivedCategory.Q.obj ((cochainDoubleFunctor EtU (-1)).obj (Arrow.mk dEt))
    let conormalMap := chart.conormalMap
    let FlU := SheafOfModules.{w} (ringCatSheaf (T.over V))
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
    let dualArrowCanonical := Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ FlU)).map dFl.op)
    ∃ hDual : dualArrow = dualArrowCanonical,
    let tEt := DerivedCategory.TStructure.t (C := EtU)
    let tFl := DerivedCategory.TStructure.t (C := FlU)
    let truncDual := tFl.truncGE 0 ⋙ tFl.truncLE 1
    let twoTerm := cochainDoubleFunctor FlU 0 ⋙ (DerivedCategory.Q (C := FlU))
    let dual := DerivedCategory.Q.obj ((cochainDoubleFunctor FlU 0).obj dualArrowCanonical)
    let sliceModules := SheafOfModules.overFunctor.{w} (ringCatSheaf T) V
    let globalTrunc := (goodTruncationArrow _).obj Krep
    let truncKU : Arrow FlU := sliceModules.mapArrow.obj globalTrunc
    let KUrep : CochainComplex FlU ℤ :=
      (sliceModules.mapHomologicalComplex (ComplexShape.up ℤ)).obj Krep
    let sliceTruncIso : truncKU ≅ (goodTruncationArrow FlU).obj KUrep :=
      goodTruncationArrowMapIso sliceModules Krep
    let globalPicardTrunc := (goodTruncationArrow _).obj additiveComplex
    let truncComparison := goodTruncationArrowMapIso forgetGlobal Krep
    let sliceAb := K.overPullback AddCommGrpCat.{w} V
    ∃ hRep : Krep = (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf T))).objPreimage
        chosenDual,
    let KrepIso : DerivedCategory.Q.obj Krep ≅ Dglobal.obj (op L) :=
      eqToIso (congrArg (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf T))).obj hRep) ≪≫
        DerivedCategory.Q.objObjPreimageIso chosenDual ≪≫ dualComparison
    let KUrepIso : DerivedCategory.Q.obj KUrep ≅ KU :=
      (sliceModules.mapDerivedCategoryFactors (C₂ := FlU)).symm.app Krep ≪≫
        restrictFl.mapIso KrepIso
    ∃ (e : (tEt.truncGE (-1)).obj LU ≅ conormal)
      (restriction : Dslice.obj (op LU) ≅ KU)
      (signedDual : dual ≅ truncDual.obj (Dslice.obj (op conormal))),
      conormalMap = (tEt.truncGEπ (-1)).app LU ≫ e.hom ∧
      isConormalTransitivityComparison dEt chart.etaleIso chart.ambientMap chart.immersionMap
        chart.smoothIso chart.conormalTruncIso conormalMap ∧
      isDerivedDualBaseChangeIso U V R T v rEt rFl vSlice square restrictionEt restrictionFl L restriction ∧
      isSignedTwoTermDualComparison U V R T vSlice dFl signedDual ∧
      let induced := signedDual.hom ≫ truncDual.map (Dslice.map conormalMap.op) ≫
        (truncDual.mapIso restriction).hom
      IsIso induced ∧
      ∃ (truncation : twoTerm.obj truncKU ≅ truncDual.obj KU)
        (roof : Arrow FlU) (toDual : roof ⟶ dualArrow) (toRestriction : roof ⟶ truncKU),
        isGoodTruncationComparison KUrep KU KUrepIso truncKU sliceTruncIso truncation ∧
        IsIso (twoTerm.map toDual) ∧ IsIso (twoTerm.map toRestriction) ∧
        twoTerm.map (toDual ≫ eqToHom hDual) ≫ induced = twoTerm.map toRestriction ≫ truncation.hom ∧
    let Jq := K.over V
    let additive := forget.mapArrow
    let quotient (arrow : Arrow FlU) :=
      let d := additive.obj arrow
      abelianQuotientStack Jq d.left d.right d.hom
    let Qrestriction := quotient truncKU
    let Qroof := quotient roof
    let restrictedTruncComparison : additive.obj truncKU ≅ sliceAb.mapArrow.obj globalPicardTrunc :=
      sliceAb.mapArrow.mapIso truncComparison
    ∃ (left : Qroof ⟶ Qdual) (right : Qroof ⟶ Qrestriction)
      (dualComparison : Qdual ⟶ Qrestriction)
      (restrictionComparison : Qrestriction ⟶ PicRestriction),
      Nonempty (left ≫ dualComparison ≅ right) ∧
      isPicardQuotientSliceComparison K V globalPicardTrunc (additive.obj truncKU)
        restrictedTruncComparison restrictionComparison ∧
      (∀ W : Over V,
        let resW := Jq.overPullback AddCommGrpCat.{w} W
        let l := additive.map toDual
        let r := additive.map toRestriction
        (left.app ⟨op W⟩).toFunctor = QuotientObject.pushforward
          (resW.map l.left) (resW.map l.right) (resW.map_commSq (CommSq.mk l.w.symm)).w ∧
        (right.app ⟨op W⟩).toFunctor = QuotientObject.pushforward
          (resW.map r.left) (resW.map r.right) (resW.map_commSq (CommSq.mk r.w.symm)).w ∧
        (left.app ⟨op W⟩).toFunctor.IsEquivalence ∧
        (right.app ⟨op W⟩).toFunctor.IsEquivalence ∧
        (dualComparison.app ⟨op W⟩).toFunctor.IsEquivalence ∧
        (restrictionComparison.app ⟨op W⟩).toFunctor.IsEquivalence) ∧
    let dualLinear := (moduleQuotient_linearPicard (T.over V) dualArrow.hom).choose
    let truncLinear := (moduleQuotient_linearPicard (T.over V) truncKU.hom).choose
    ∃ (Fd : PicardStackMorphism Qdual Qrestriction
        (fun W => dualLinear.monoidal W.as.unop) (fun W => truncLinear.monoidal W.as.unop)
        (fun W => dualLinear.symmetric W.as.unop) (fun W => truncLinear.symmetric W.as.unop)
        (fun f => dualLinear.restrictionMonoidal f) (fun f => truncLinear.restrictionMonoidal f))
      (Fr : PicardStackMorphism Qrestriction PicRestriction
        (fun W => truncLinear.monoidal W.as.unop) (fun W => restrictedLinear.monoidal W.as.unop)
        (fun W => truncLinear.symmetric W.as.unop) (fun W => restrictedLinear.symmetric W.as.unop)
        (fun f => truncLinear.restrictionMonoidal f) (fun f => restrictedLinear.restrictionMonoidal f)),
      Fd.toStrongTrans = dualComparison ∧ Fr.toStrongTrans = restrictionComparison ∧
      (Fd.comp Fr).toStrongTrans = comparison ∧
      Nonempty (PicardStackScalarCompatibility dualLinear truncLinear Fd) ∧
      Nonempty (PicardStackScalarCompatibility truncLinear restrictedLinear Fr) := by
  intro OU forget ad Qdual forgetGlobal additiveComplex PicRestriction
    EtU restrictEt dEt LU restrictedLinear comparison chart
  exact Iff.rfl

end HodgeAtoms.Stack
