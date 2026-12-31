module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.goodTruncationArrowMapIso.chart_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.slice.obstruction_class

/-!
# The class of a point of a normal cone chart in the dual of a complex

The class of a point of the chart of the normal sheaf, followed by the dual of an obstruction map, is
computed by a map of complexes which represents the obstruction map on the chart.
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
/-- Let `φ` be a map from a complex `P` to `L`, represented on the chart, after the conormal map of the
chart, by a map `f` of complexes, and let `β` be the corresponding map from the signed dual of the chart
to the pullback of the signed dual of `P`. An object `y` of the quotient stack of the chart goes to an
object of the Picard stack of the chosen complex whose value `z` in the homology of the dual of `L`,
followed by the dual of `φ`, is given by `β` through the canonical realization of the derived dual of
`P`. -/
theorem normalChartPicardRoof_obstruction_class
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
    [(Sheaf.modulePullback R T v).Additive]
    [(Sheaf.modulePullback (R.over U) (T.over V) vSlice).Additive]
    [(Sheaf.modulePullback R (R.over U) rEt).Additive]
    [(Sheaf.modulePullback T (T.over V) rFl).Additive]
    [∀ W : D, HasWeakSheafify (K.over W) (Type w)]
    [∀ W : D, (K.over W).WEqualsLocallyBijective (Type w)]
    (P : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)
    {L : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))} (φ : DerivedCategory.Q.obj P ⟶ L)
    (Krep : CochainComplex (SheafOfModules.{w} (ringCatSheaf T)) ℤ)
    {M G : SheafOfModules.{w} (ringCatSheaf (T.over V))} (dFl : M ⟶ G)
    [HasSheafify K AddCommGrpCat.{w}] [HasSheafify (K.over V) AddCommGrpCat.{w}]
    [HasDerivedCategory.{w} (Sheaf K AddCommGrpCat.{w})] :
    letI := derived_monoidal_structure T
    letI := derived_monoidal_structure (T.over V)
    letI := (derivedSheafMonoidalClosed T).some
    letI := (derivedSheafMonoidalClosed (T.over V)).some
    let overEt := SheafOfModules.overFunctor.{w} (ringCatSheaf R) U
    let overFl : SheafOfModules.{w} (ringCatSheaf T) ⥤ SheafOfModules.{w} (ringCatSheaf (T.over V)) :=
      SheafOfModules.overFunctor.{w} (ringCatSheaf T) V
    let QFl := DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf (T.over V)))
    let Dglobal : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)))ᵒᵖ ⥤
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T)) :=
      (Sheaf.ringedToposTotalLeftPullback R T v).op ⋙ (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    let Dslice : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U))))ᵒᵖ ⥤
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V))) :=
      (Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) vSlice).op ⋙
        (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    let restrictEt := overEt.mapDerivedCategory
      (C₁ := SheafOfModules.{w} (ringCatSheaf R))
      (C₂ := SheafOfModules.{w} (ringCatSheaf (R.over U)))
    let restrictFl := overFl.mapDerivedCategory
      (C₁ := SheafOfModules.{w} (ringCatSheaf T))
      (C₂ := SheafOfModules.{w} (ringCatSheaf (T.over V)))
    let cochainEt := NatIso.mapHomologicalComplex restrictionEt (ComplexShape.up ℤ)
    let cochainFl := NatIso.mapHomologicalComplex restrictionFl (ComplexShape.up ℤ)
    let σ := (Sheaf.modulePullbackCompIso v rFl).symm ≪≫
      (Sheaf.modulePullbackTwoIso.{w} (R := R) (S := T.over V) (f := rEt.comp vSlice)
        (f' := v.comp rFl) square).symm ≪≫ Sheaf.modulePullbackCompIso rEt vSlice
    let Fv := (Sheaf.modulePullback R T v).mapHomologicalComplex (ComplexShape.up ℤ)
    let Fs := (Sheaf.modulePullback (R.over U) (T.over V) vSlice).mapHomologicalComplex
      (ComplexShape.up ℤ)
    let PU := (overEt.mapHomologicalComplex (ComplexShape.up ℤ)).obj P
    let ψ : (overFl.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (Fv.obj ((sheafCochainDual R).obj (op P))) ⟶ Fs.obj ((sheafCochainDual (R.over U)).obj (op PU)) :=
      cochainFl.inv.app (Fv.obj ((sheafCochainDual R).obj (op P))) ≫
        (mapCochainSquare σ.hom).app ((sheafCochainDual R).obj (op P)) ≫
          Fs.map (pullbackCochainDualComparison R (R.over U) rEt P) ≫
            Fs.map ((sheafCochainDual (R.over U)).map (cochainEt.app P).inv.op)
    let Pet := (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf (R.over U))) (-1)).obj
      (Arrow.mk ((Sheaf.moduleDirectImage vSlice).map dFl))
    let Pfl := (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf (T.over V))) (-1)).obj
      (Arrow.mk dFl)
    let dualArrow : Arrow (SheafOfModules.{w} (ringCatSheaf (T.over V))) :=
      Arrow.mk ((MonoidalClosed.internalHom.flip.obj
        (𝟙_ (SheafOfModules.{w} (ringCatSheaf (T.over V))))).map dFl.op)
    let forget : SheafOfModules.{w} (ringCatSheaf (T.over V)) ⥤ Sheaf (K.over V) AddCommGrpCat.{w} :=
      SheafOfModules.toSheaf (ringCatSheaf (T.over V))
    let forgetGlobal : SheafOfModules.{w} (ringCatSheaf T) ⥤ Sheaf K AddCommGrpCat.{w} :=
      SheafOfModules.toSheaf (ringCatSheaf T)
    let R₁ := K.overPullback AddCommGrpCat.{w} V
    let PD := Fv.obj ((sheafCochainDual R).obj (op P))
    let dualComplex := (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf (T.over V))) 0).obj
      (Arrow.mk ((MonoidalClosed.internalHom.flip.obj
        (𝟙_ (SheafOfModules.{w} (ringCatSheaf (T.over V))))).map dFl.op))
    let additiveComplex := (forgetGlobal.mapHomologicalComplex (ComplexShape.up ℤ)).obj Krep
    let PicRestriction := (Over.forget V).op.toPseudofunctor.comp
      (picardStackOfComplex K additiveComplex)
    let ad := forget.mapArrow.obj dualArrow
    let pulledL := (Sheaf.ringedToposTotalLeftPullback R T v).obj L
    let chosenDual : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T)) :=
      (@ihom _ _ _ pulledL ((derivedSheafMonoidalClosedData T).closed pulledL)).obj (𝟙_ _)
    let dualComparison : chosenDual ≅ Dglobal.obj (op L) := by
      exact ((@ihom.adjunction _ _ _ pulledL
        ((derivedSheafMonoidalClosedData T).closed pulledL)).rightAdjointUniq
          (@ihom.adjunction _ _ _ pulledL
            ((derivedSheafMonoidalClosed T).some.closed pulledL))).app (𝟙_ _)
    ∀ (restrictedLinear : StructureSheafLinearPicardStack (K.over V) (T.over V) PicRestriction)
      (comparison : abelianQuotientStack (K.over V) ad.left ad.right ad.hom ⟶ PicRestriction)
      (chart : NormalChartTransitivityData ((Sheaf.moduleDirectImage vSlice).map dFl)
        (restrictEt.obj L))
      (_ : normalChartPicardRoof U V R T v rEt rFl vSlice square restrictionEt restrictionFl L Krep
        dFl dualArrow restrictedLinear comparison chart),
      ∃ (_ : Krep = (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf T))).objPreimage
          chosenDual) (Ξ : TwoTermDualData (R.over U) (T.over V) vSlice dFl),
        ∀ (f : PU ⟶ Pet)
          (_ : (overEt.mapDerivedCategoryFactors
              (C₂ := SheafOfModules.{w} (ringCatSheaf (R.over U)))).hom.app P ≫
                DerivedCategory.Q.map f = restrictEt.map φ ≫ chart.conormalMap)
          (β : (sheafCochainDual (T.over V)).obj (op Pfl) ⟶
            (overFl.mapHomologicalComplex (ComplexShape.up ℤ)).obj
              (Fv.obj ((sheafCochainDual R).obj (op P)))),
          β ≫ ψ ≫ pullbackCochainDualComparison (R.over U) (T.over V) vSlice PU =
              (sheafCochainDual (T.over V)).map (Fs.map f ≫ Ξ.counitChain).op →
            ∀ (Z : SheafOfModules.{w} (ringCatSheaf T)) (x : Z ⟶ PD.X 1) (hx : x ≫ PD.d 1 2 = 0)
              (β₁ : dualArrow.right ⟶ overFl.obj Z)
              (_ : β₁ ≫ overFl.map x = doubleInclusion dualArrow ≫ (Ξ.dualIso.inv ≫ β).f 1)
              (sg : overFl ⋙ forget ≅ forgetGlobal ⋙ R₁) (_ : ∀ M, sg.hom.app M = 𝟙 _)
              (Θ' : cokernel (forget.map dualArrow.hom) ⟶ R₁.obj
                ((DerivedCategory.homologyFunctor (Sheaf K AddCommGrpCat.{w}) 1).obj
                  (forgetGlobal.mapDerivedCategory.obj
                    (Dglobal.obj (op (DerivedCategory.Q.obj P))))))
              (_ : cokernel.π (forget.map dualArrow.hom) ≫ Θ' =
                forget.map β₁ ≫ sg.hom.app Z ≫
                  R₁.map (derivedCycleClass
                      ((forgetGlobal.mapHomologicalComplex (ComplexShape.up ℤ)).obj PD)
                      (forgetGlobal.map x) (map_cycle_d forgetGlobal PD x hx) ≫
                    (DerivedCategory.homologyFunctor (Sheaf K AddCommGrpCat.{w}) 1).map
                      (forgetGlobal.mapDerivedCategoryFactors.inv.app PD ≫
                        forgetGlobal.mapDerivedCategory.map (pullbackDualRealization R T v P))))
              (W : Over V) (y : sliceQuotientObjects (K.over V) ad.left ad.right ad.hom W),
              ∃ z : ((DerivedCategory.homologyFunctor (Sheaf K AddCommGrpCat.{w}) 1).obj
                  (forgetGlobal.mapDerivedCategory.obj (Dglobal.obj (op L)))).obj.obj (op W.left),
                (∀ (γ : cokernel ((goodTruncationArrow _).obj additiveComplex).hom ⟶
                    (DerivedCategory.homologyFunctor (Sheaf K AddCommGrpCat.{w}) 1).obj
                      (forgetGlobal.mapDerivedCategory.obj (Dglobal.obj (op L))))
                  (hRep : Krep = (DerivedCategory.Q
                    (C := SheafOfModules.{w} (ringCatSheaf T))).objPreimage chosenDual),
                  cokernel.π ((goodTruncationArrow _).obj additiveComplex).hom ≫ γ =
                    derivedCycleClass additiveComplex (kernel.ι (additiveComplex.d 1 2))
                        (kernel.condition _) ≫
                      (DerivedCategory.homologyFunctor (Sheaf K AddCommGrpCat.{w}) 1).map
                        (forgetGlobal.mapDerivedCategoryFactors.inv.app Krep ≫
                          forgetGlobal.mapDerivedCategory.map
                            (eqToIso (congrArg (DerivedCategory.Q
                              (C := SheafOfModules.{w} (ringCatSheaf T))).obj hRep) ≪≫
                              DerivedCategory.Q.objObjPreimageIso chosenDual ≪≫
                                dualComparison).hom) →
                  quotientObjectValue γ W.left (show sliceQuotientObjects K
                      ((goodTruncationArrow _).obj additiveComplex).left
                      ((goodTruncationArrow _).obj additiveComplex).right
                      ((goodTruncationArrow _).obj additiveComplex).hom W.left from
                        (comparison.app ⟨op W⟩).toFunctor.obj y) = z) ∧
                ((DerivedCategory.homologyFunctor (Sheaf K AddCommGrpCat.{w}) 1).map
                  (forgetGlobal.mapDerivedCategory.map (Dglobal.map φ.op))).hom.app (op W.left) z =
                    Θ'.hom.app (op W) (quotientObjectClass W y) := by
  intro overEt overFl QFl Dglobal Dslice restrictEt restrictFl cochainEt cochainFl σ Fv Fs PU ψ
    Pet Pfl dualArrow forget forgetGlobal R₁ PD dualComplex additiveComplex PicRestriction ad pulledL
    chosenDual dualComparison restrictedLinear comparison chart hroof
  obtain ⟨hRep, restriction, θ, hbc, hsd, hval⟩ :=
    normalChartPicardRoof_exists_dualMap U V R T v rEt rFl vSlice square restrictionEt restrictionFl L
      Krep dFl restrictedLinear comparison chart hroof
  obtain ⟨Ξ, hΞ⟩ := isSignedTwoTermDualMap_obstruction_class U V R T v rEt rFl vSlice square
    restrictionEt restrictionFl dFl P φ restriction hbc θ hsd
  refine ⟨hRep, Ξ, fun f hf β hβ Z x hx β₁ hβ₁ sg hsg Θ' hΘ' W y => ?_⟩
  obtain ⟨Θ, hΘ, hcmp⟩ := hΞ chart.conormalMap f hf β hβ Z x hx β₁ hβ₁ sg
  exact ⟨Θ.hom.app (op W) (quotientObjectClass W y),
    fun γ _ hγ => hval sg hsg γ hγ Θ hΘ W y,
    slice_value_comp Θ _ Θ' (hcmp Θ' hΘ') W (quotientObjectClass W y) _ rfl⟩

end HodgeAtoms.Stack
