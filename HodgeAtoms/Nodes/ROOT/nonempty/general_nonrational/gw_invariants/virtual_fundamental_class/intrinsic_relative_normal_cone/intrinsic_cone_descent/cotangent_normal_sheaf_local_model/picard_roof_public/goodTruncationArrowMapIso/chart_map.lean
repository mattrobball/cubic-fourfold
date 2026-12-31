module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.goodTruncationArrowMapIso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isSignedTwoTermDualMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isSignedTwoTermDualMap.api

/-!
# The class of a point of a normal cone chart and the signed dual map of the chart
-/

public section

set_option autoImplicit false
set_option synthInstance.maxSize 512

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false in
/-- The comparison given by the roof of a normal chart takes an object of the quotient stack of the
dual of `d` to an object whose class is given by a signed dual map of the chart, followed by the dual
of the conormal map and the restriction isomorphism. -/
theorem normalChartPicardRoof_exists_dualMap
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
    [HasSheafify K AddCommGrpCat.{w}] [HasSheafify (K.over V) AddCommGrpCat.{w}]
    [HasDerivedCategory.{w} (Sheaf K AddCommGrpCat.{w})] :
    let FlU := SheafOfModules.{w} (ringCatSheaf (T.over V))
    let EtU := SheafOfModules.{w} (ringCatSheaf (R.over U))
    let dualArrow : Arrow FlU := Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ FlU)).map dFl.op)
    let forget : FlU ⥤ Sheaf (K.over V) AddCommGrpCat.{w} :=
      SheafOfModules.toSheaf (ringCatSheaf (T.over V))
    let ad := forget.mapArrow.obj dualArrow
    let Qdual := abelianQuotientStack (K.over V) ad.left ad.right ad.hom
    let forgetGlobal : SheafOfModules.{w} (ringCatSheaf T) ⥤ Sheaf K AddCommGrpCat.{w} :=
      SheafOfModules.toSheaf (ringCatSheaf T)
    let additiveComplex := (forgetGlobal.mapHomologicalComplex (ComplexShape.up ℤ)).obj Krep
    let PicRestriction := (Over.forget V).op.toPseudofunctor.comp
      (picardStackOfComplex K additiveComplex)
    ∀ (restrictedLinear : StructureSheafLinearPicardStack (K.over V) (T.over V) PicRestriction)
      (comparison : Qdual ⟶ PicRestriction),
    let restrictEt := (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).mapDerivedCategory
      (C₁ := SheafOfModules.{w} (ringCatSheaf R)) (C₂ := EtU)
    let dEt := (Sheaf.moduleDirectImage vSlice).map dFl
    let LU := restrictEt.obj L
    ∀ (chart : NormalChartTransitivityData dEt LU),
    normalChartPicardRoof U V R T v rEt rFl vSlice square restrictionEt restrictionFl L Krep dFl
      dualArrow restrictedLinear comparison chart →
    let conormal := DerivedCategory.Q.obj ((cochainDoubleFunctor EtU (-1)).obj (Arrow.mk dEt))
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
    let dual := DerivedCategory.Q.obj ((cochainDoubleFunctor FlU 0).obj dualArrow)
    let R₁ := K.overPullback AddCommGrpCat.{w} V
    let pulledL := (Sheaf.ringedToposTotalLeftPullback R T v).obj L
    let chosenDual : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T)) :=
      (@ihom _ _ _ pulledL ((derivedSheafMonoidalClosedData T).closed pulledL)).obj (𝟙_ _)
    let dualComparison : chosenDual ≅ Dglobal.obj (op L) := by
      exact ((@ihom.adjunction _ _ _ pulledL
        ((derivedSheafMonoidalClosedData T).closed pulledL)).rightAdjointUniq
          (@ihom.adjunction _ _ _ pulledL
            ((derivedSheafMonoidalClosed T).some.closed pulledL))).app (𝟙_ _)
    ∃ (hRep : Krep = (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf T))).objPreimage
        chosenDual)
      (restriction : Dslice.obj (op LU) ≅ restrictFl.obj (Dglobal.obj (op L)))
      (θ : dual ⟶ Dslice.obj (op conormal)),
      isDerivedDualBaseChangeIso U V R T v rEt rFl vSlice square restrictionEt restrictionFl L
        restriction ∧
      isSignedTwoTermDualMap U V R T vSlice dFl θ ∧
        ∀ (σ : sliceModules ⋙ forget ≅ forgetGlobal ⋙ R₁), (∀ M, σ.hom.app M = 𝟙 _) →
        ∀ (γ : cokernel ((goodTruncationArrow _).obj additiveComplex).hom ⟶
            (DerivedCategory.homologyFunctor (Sheaf K AddCommGrpCat.{w}) 1).obj
              (forgetGlobal.mapDerivedCategory.obj (Dglobal.obj (op L)))),
          cokernel.π ((goodTruncationArrow _).obj additiveComplex).hom ≫ γ =
            derivedCycleClass additiveComplex (kernel.ι (additiveComplex.d 1 2))
                (kernel.condition _) ≫
              (DerivedCategory.homologyFunctor (Sheaf K AddCommGrpCat.{w}) 1).map
                (forgetGlobal.mapDerivedCategoryFactors.inv.app Krep ≫
                  forgetGlobal.mapDerivedCategory.map
                    (eqToIso (congrArg (DerivedCategory.Q
                      (C := SheafOfModules.{w} (ringCatSheaf T))).obj hRep) ≪≫
                      DerivedCategory.Q.objObjPreimageIso chosenDual ≪≫ dualComparison).hom) →
        ∀ (Θ : cokernel ad.hom ⟶ R₁.obj
            ((DerivedCategory.homologyFunctor (Sheaf K AddCommGrpCat.{w}) 1).obj
              (forgetGlobal.mapDerivedCategory.obj (Dglobal.obj (op L))))),
          cokernel.π ad.hom ≫ Θ =
            forget.map (derivedCycleClass ((cochainDoubleFunctor FlU 0).obj dualArrow)
                (doubleInclusion dualArrow) (doubleInclusion_d dualArrow) ≫
              (DerivedCategory.homologyFunctor FlU 1).map
                (θ ≫ Dslice.map chart.conormalMap.op ≫ restriction.hom)) ≫
              homologySquare sliceModules forget forgetGlobal R₁ σ (Dglobal.obj (op L)) →
        ∀ (W : Over V) (y : sliceQuotientObjects (K.over V) ad.left ad.right ad.hom W),
          quotientObjectValue γ W.left (show sliceQuotientObjects K
              ((goodTruncationArrow _).obj additiveComplex).left
              ((goodTruncationArrow _).obj additiveComplex).right
              ((goodTruncationArrow _).obj additiveComplex).hom W.left from
                (comparison.app ⟨op W⟩).toFunctor.obj y) =
            Θ.hom.app (op W) (quotientObjectClass W y) := by
  intro FlU EtU dualArrow forget ad Qdual forgetGlobal additiveComplex PicRestriction
    restrictedLinear comparison restrictEt dEt LU chart h conormal sliceModules restrictFl
    Dglobal Dslice dual R₁ pulledL chosenDual dualComparison
  obtain ⟨hRep, restriction, signedDual, hbc, hsd, hval⟩ :=
    normalChartPicardRoof_value U V R T v rEt rFl vSlice square restrictionEt restrictionFl L Krep dFl
      restrictedLinear comparison chart h
  obtain ⟨δ, θ, hδ, hθ, hmap⟩ :=
    isSignedTwoTermDualComparison_exists_map U V R T vSlice dFl signedDual hsd
  exact ⟨hRep, restriction, θ, hbc, hmap, hval δ θ hδ hθ⟩

end HodgeAtoms.Stack
