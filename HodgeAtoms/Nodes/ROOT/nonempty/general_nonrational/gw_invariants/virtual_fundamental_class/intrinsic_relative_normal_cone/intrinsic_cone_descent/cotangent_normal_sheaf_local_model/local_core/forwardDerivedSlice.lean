module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isPicardQuotientSliceComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.goodTruncationArrowMapIso
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed

public noncomputable section
open CategoryTheory Opposite Limits MonoidalCategory MonoidalClosed Bicategory
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.CotangentLocal

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

set_option backward.isDefEq.respectTransparency false in
/-- A map from the quotient stack of an arrow of modules on a slice to the restriction of the
quotient stack of an arrow of modules on the site represents a map `φ` of the derived category
when `φ` has a roof of arrows whose two quotient pushforwards are compared by it. -/
structure IsDerivedQuotientSlice {C : Type 1} [SmallCategory C]
    {J : GrothendieckTopology C} (O : Sheaf J CommRingCat.{1}) (q : C)
    [J.HasSheafCompose (forget₂ CommRingCat.{1} RingCat.{1})]
    [(J.over q).HasSheafCompose (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasWeakSheafify (J.over q) AddCommGrpCat.{1}]
    [(J.over q).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [∀ W : Over q, HasWeakSheafify ((J.over q).over W) (Type 1)]
    [∀ W : Over q, ((J.over q).over W).WEqualsLocallyBijective (Type 1)]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (O.over q)))]
    (d : Arrow (SheafOfModules.{1} (ringCatSheaf O)))
    (a : Arrow (SheafOfModules.{1} (ringCatSheaf (O.over q))))
    (φ : (cochainDoubleFunctor (SheafOfModules.{1} (ringCatSheaf (O.over q))) 0 ⋙
        DerivedCategory.Q).obj a ⟶
      (cochainDoubleFunctor (SheafOfModules.{1} (ringCatSheaf (O.over q))) 0 ⋙
        DerivedCategory.Q).obj ((SheafOfModules.overFunctor.{1} (ringCatSheaf O) q).mapArrow.obj d))
    (c : let t := (SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj d
      let v := (SheafOfModules.toSheaf (ringCatSheaf (O.over q))).mapArrow.obj a
      abelianQuotientStack (J.over q) v.left v.right v.hom ⟶
        (Over.forget q).op.toPseudofunctor.comp (abelianQuotientStack J t.left t.right t.hom)) :
    Prop where
  exists_roof :
    let d' := (SheafOfModules.overFunctor.{1} (ringCatSheaf O) q).mapArrow.obj d
    let G := cochainDoubleFunctor (SheafOfModules.{1} (ringCatSheaf (O.over q))) 0 ⋙
      DerivedCategory.Q
    let W := SheafOfModules.toSheaf (ringCatSheaf (O.over q))
    let t := (SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj d
    ∃ (roof : Arrow (SheafOfModules.{1} (ringCatSheaf (O.over q))))
      (l : roof ⟶ a) (r : roof ⟶ d')
      (gl : (PicardStackDiagram.ofArrow (J.over q) (W.mapArrow.obj roof)).Hom
        (PicardStackDiagram.ofArrow (J.over q) (W.mapArrow.obj a))
        (quotientPicardRestriction (J.over q) _) (quotientPicardRestriction (J.over q) _))
      (gr : (PicardStackDiagram.ofArrow (J.over q) (W.mapArrow.obj roof)).Hom
        (PicardStackDiagram.ofArrow (J.over q) (W.mapArrow.obj d'))
        (quotientPicardRestriction (J.over q) _) (quotientPicardRestriction (J.over q) _)),
      IsIso (G.map l) ∧ G.map l ≫ φ = G.map r ∧
      IsAdditiveQuotientPushforward (J.over q) (W.mapArrow.map l) gl ∧
      IsAdditiveQuotientPushforward (J.over q) (W.mapArrow.map r) gr ∧
      Nonempty ((show abelianQuotientStack (J.over q) (W.mapArrow.obj roof).left
            (W.mapArrow.obj roof).right (W.mapArrow.obj roof).hom ⟶
          abelianQuotientStack (J.over q) (W.mapArrow.obj a).left (W.mapArrow.obj a).right
            (W.mapArrow.obj a).hom from gl.toStrongTrans) ≫ c ≫
          abelianQuotientStackSliceRestriction J t.left t.right t.hom q ≅
        (show abelianQuotientStack (J.over q) (W.mapArrow.obj roof).left
            (W.mapArrow.obj roof).right (W.mapArrow.obj roof).hom ⟶
          abelianQuotientStack (J.over q) (W.mapArrow.obj d').left (W.mapArrow.obj d').right
            (W.mapArrow.obj d').hom from gr.toStrongTrans))

end HodgeAtoms.Stack.CotangentLocal

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false in
/-- The map of the derived category from the dual of the conormal differential on a chart to the
restricted truncation of the global dual, given by the dual of the conormal map of the chart. -/
def isNormalChartDualMap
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
    (twoTerm.obj dualArrow ⟶ twoTerm.obj
      ((SheafOfModules.overFunctor.{w} (ringCatSheaf T) V).mapArrow.obj
        ((goodTruncationArrow _).obj Krep))) →
    NormalChartTransitivityData dEt (restrictEt.obj L) → Prop := by
  intro FlU EtU restrictEt dEt twoTerm dualArrow φ chart
  exact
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
      (signedDual : dual ≅ truncDual.obj (Dslice.obj (op conormal)))
      (truncation : twoTerm.obj truncKU ≅ truncDual.obj KU),
      isDerivedDualBaseChangeIso U V R T v rEt rFl vSlice square restrictionEt restrictionFl L
        restriction ∧
      isSignedTwoTermDualComparison U V R T vSlice dFl signedDual ∧
      isGoodTruncationComparison KUrep KU KUrepIso truncKU sliceTruncIso truncation ∧
      φ ≫ truncation.hom = signedDual.hom ≫ truncDual.map (Dslice.map conormalMap.op) ≫
        (truncDual.mapIso restriction).hom

set_option backward.isDefEq.respectTransparency false in
/-- A comparison of the quotient stack of the dual conormal differential on a chart with the
restricted quotient stack of the good truncation represents the map of the derived category dual
to the conormal map of the chart. -/
def isNormalChartSliceComparison
    {C D : Type 1} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (U : C) (V : D)
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasWeakSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasWeakSheafify K AddCommGrpCat.{1}] [K.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{1}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{1}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [∀ W : Over V, HasWeakSheafify ((K.over V).over W) (Type 1)]
    [∀ W : Over V, ((K.over V).over W).WEqualsLocallyBijective (Type 1)]
    (R : Sheaf J CommRingCat.{1}) (T : Sheaf K CommRingCat.{1})
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf T))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (R.over U)))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (T.over V)))]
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
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{1} (ringCatSheaf R) U)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{1} (ringCatSheaf R) U)]
    [(SheafOfModules.overFunctor.{1} (ringCatSheaf R) U).Additive]
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{1} (ringCatSheaf T) V)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{1} (ringCatSheaf T) V)]
    [(SheafOfModules.overFunctor.{1} (ringCatSheaf T) V).Additive]
    (L : DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R)))
    (Krep : CochainComplex (SheafOfModules.{1} (ringCatSheaf T)) ℤ)
    {M G : SheafOfModules.{1} (ringCatSheaf (T.over V))} (dFl : M ⟶ G)
    (dualArrow : Arrow (SheafOfModules.{1} (ringCatSheaf (T.over V)))) :
    let t := (SheafOfModules.toSheaf (ringCatSheaf T)).mapArrow.obj
      ((goodTruncationArrow _).obj Krep)
    let ad := (SheafOfModules.toSheaf (ringCatSheaf (T.over V))).mapArrow.obj dualArrow
    let EtU := SheafOfModules.{1} (ringCatSheaf (R.over U))
    let restrictEt := (SheafOfModules.overFunctor.{1} (ringCatSheaf R) U).mapDerivedCategory
      (C₁ := SheafOfModules.{1} (ringCatSheaf R)) (C₂ := EtU)
    let dEt := (Sheaf.moduleDirectImage vSlice).map dFl
    (abelianQuotientStack (K.over V) ad.left ad.right ad.hom ⟶
      (Over.forget V).op.toPseudofunctor.comp (abelianQuotientStack K t.left t.right t.hom)) →
    NormalChartTransitivityData dEt (restrictEt.obj L) → Prop := by
  intro t ad EtU restrictEt dEt c chart
  exact
    let FlU := SheafOfModules.{1} (ringCatSheaf (T.over V))
    let twoTerm := cochainDoubleFunctor FlU 0 ⋙ (DerivedCategory.Q (C := FlU))
    let trunc := (goodTruncationArrow _).obj Krep
    let canonical := Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ FlU)).map dFl.op)
    ∃ (hDual : dualArrow = canonical)
      (φ : twoTerm.obj canonical ⟶ twoTerm.obj
        ((SheafOfModules.overFunctor.{1} (ringCatSheaf T) V).mapArrow.obj trunc)),
      isNormalChartDualMap U V R T v rEt rFl vSlice square restrictionEt restrictionFl L Krep
        dFl φ chart ∧
      CotangentLocal.IsDerivedQuotientSlice T V trunc dualArrow
        (twoTerm.map (eqToHom hDual) ≫ φ) c

set_option backward.isDefEq.respectTransparency false in
/-- The comparison of a chart represents a map of the derived category which is dual to the
conormal map of the chart. -/
theorem isNormalChartSliceComparison.exists_dualMap
    {C D : Type 1} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (U : C) (V : D)
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasWeakSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasWeakSheafify K AddCommGrpCat.{1}] [K.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{1}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{1}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [∀ W : Over V, HasWeakSheafify ((K.over V).over W) (Type 1)]
    [∀ W : Over V, ((K.over V).over W).WEqualsLocallyBijective (Type 1)]
    (R : Sheaf J CommRingCat.{1}) (T : Sheaf K CommRingCat.{1})
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf T))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (R.over U)))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (T.over V)))]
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
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{1} (ringCatSheaf R) U)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{1} (ringCatSheaf R) U)]
    [(SheafOfModules.overFunctor.{1} (ringCatSheaf R) U).Additive]
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{1} (ringCatSheaf T) V)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{1} (ringCatSheaf T) V)]
    [(SheafOfModules.overFunctor.{1} (ringCatSheaf T) V).Additive]
    (L : DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R)))
    (Krep : CochainComplex (SheafOfModules.{1} (ringCatSheaf T)) ℤ)
    {M G : SheafOfModules.{1} (ringCatSheaf (T.over V))} (dFl : M ⟶ G) :
    let t := (SheafOfModules.toSheaf (ringCatSheaf T)).mapArrow.obj
      ((goodTruncationArrow _).obj Krep)
    let FlU := SheafOfModules.{1} (ringCatSheaf (T.over V))
    let canonical := Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ FlU)).map dFl.op)
    let ad := (SheafOfModules.toSheaf (ringCatSheaf (T.over V))).mapArrow.obj canonical
    ∀ {c : abelianQuotientStack (K.over V) ad.left ad.right ad.hom ⟶
        (Over.forget V).op.toPseudofunctor.comp (abelianQuotientStack K t.left t.right t.hom)}
      {chart}, isNormalChartSliceComparison U V R T v rEt rFl vSlice square restrictionEt
        restrictionFl L Krep dFl canonical c chart →
      ∃ φ, isNormalChartDualMap U V R T v rEt rFl vSlice square restrictionEt restrictionFl L Krep
          dFl φ chart ∧
        CotangentLocal.IsDerivedQuotientSlice T V ((goodTruncationArrow _).obj Krep) canonical φ c := by
  refine fun {c chart} hc => ?_
  obtain ⟨hDual, φ, h1, h2⟩ := hc
  refine ⟨φ, h1, ?_⟩
  rwa [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp] at h2

end HodgeAtoms.Stack
