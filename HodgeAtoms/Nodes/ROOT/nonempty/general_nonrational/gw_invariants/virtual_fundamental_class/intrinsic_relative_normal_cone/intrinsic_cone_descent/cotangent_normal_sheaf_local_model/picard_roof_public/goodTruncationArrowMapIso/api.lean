module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.goodTruncationArrowMapIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.closed_substack_class.chart_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.goodTruncationArrowMapIso

/-!
# The class of a point of a normal cone chart in the homology of the derived dual

The Picard comparison of a normal chart, given by a roof, acts on classes of objects by the map on
homology in degree one induced by the dual of the conormal map.
-/

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w

/-- A composite whose second factor is the image of a map, regrouped along a trivial
identification. -/
private theorem roof_regroup {A D : Type*} [Category* A] [Category* D] (F : A ⥤ D)
    {Φ : D ⥤ D} {r d t : A} (a : r ⟶ d) (h : d = d) (m : r ⟶ t) {X Y Z : D}
    {s : F.obj d ⟶ Φ.obj X} {c : X ⟶ Y} {i : Y ≅ Z} {q : F.obj t ⟶ Φ.obj Z}
    (hr : F.map (a ≫ eqToHom h) ≫ s ≫ Φ.map c ≫ (Φ.mapIso i).hom = F.map m ≫ q)
    {δ : F.obj d ⟶ Φ.obj (F.obj d)} {θ : F.obj d ⟶ X} (hs : s = δ ≫ Φ.map θ) :
    F.map a ≫ δ ≫ Φ.map (θ ≫ c ≫ i.hom) = F.map m ≫ q := by
  subst hs
  rw [← hr, eqToHom_refl, Category.comp_id, Functor.map_comp, Functor.map_comp, Category.assoc]
  rfl

/-- The comparison of the restriction of the good truncation with the truncation of the restricted
complex of abelian sheaves, on the targets of the arrows. -/
private theorem exists_restricted_truncation {D : Type w} [SmallCategory D]
    {K : GrothendieckTopology D} (V : D) [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{w}]
    [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ W : Over V, HasWeakSheafify ((K.over V).over W) (Type w)]
    [∀ W : Over V, ((K.over V).over W).WEqualsLocallyBijective (Type w)]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    (T : Sheaf K CommRingCat.{w})
    (Krep : CochainComplex (SheafOfModules.{w} (ringCatSheaf T)) ℤ) :
    let FlU := SheafOfModules.{w} (ringCatSheaf (T.over V))
    let forget : FlU ⥤ Sheaf (K.over V) AddCommGrpCat.{w} :=
      SheafOfModules.toSheaf (ringCatSheaf (T.over V))
    let forgetGlobal : SheafOfModules.{w} (ringCatSheaf T) ⥤ Sheaf K AddCommGrpCat.{w} :=
      SheafOfModules.toSheaf (ringCatSheaf T)
    let sliceModules : SheafOfModules.{w} (ringCatSheaf T) ⥤ FlU :=
      SheafOfModules.overFunctor.{w} (ringCatSheaf T) V
    let R₁ := K.overPullback AddCommGrpCat.{w} V
    let trunc := (goodTruncationArrow _).obj Krep
    let globalTrunc := (goodTruncationArrow _).obj
      ((forgetGlobal.mapHomologicalComplex (ComplexShape.up ℤ)).obj Krep)
    let truncComparison : forgetGlobal.mapArrow.obj trunc ≅ globalTrunc :=
      goodTruncationArrowMapIso forgetGlobal Krep
    let restrictedTrunc : Arrow (Sheaf (K.over V) AddCommGrpCat.{w}) :=
      forget.mapArrow.obj (sliceModules.mapArrow.obj trunc)
    let restrictedComparison : restrictedTrunc ≅ R₁.mapArrow.obj globalTrunc :=
      R₁.mapArrow.mapIso truncComparison
    ∀ (σ : sliceModules ⋙ forget ≅ forgetGlobal ⋙ R₁), (∀ M, σ.hom.app M = 𝟙 _) →
      ∃ e : restrictedTrunc ≅ R₁.mapArrow.obj globalTrunc, e = restrictedComparison ∧
        e.hom.right = σ.hom.app (kernel (Krep.d 1 2)) ≫
          R₁.map (truncComparison.hom.right ≫ (Iso.refl globalTrunc).hom.right) := by
  intro FlU forget forgetGlobal sliceModules R₁ trunc globalTrunc truncComparison restrictedTrunc
    restrictedComparison σ hσ
  refine ⟨restrictedComparison, rfl, ?_⟩
  rw [hσ]
  exact (Category.id_comp _).symm.trans
    (congrArg (𝟙 _ ≫ ·) (congrArg R₁.map (Category.comp_id _).symm))

set_option backward.isDefEq.respectTransparency false in
/-- The comparison given by the roof of a normal chart takes an object of the quotient stack of the
dual of `d` to an object whose image in the homology in degree one of the derived dual is the image
of the class of the object under the map induced by the signed dual, the dual of the conormal map
and the restriction isomorphism. -/
theorem normalChartPicardRoof_value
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
    let truncDual := (DerivedCategory.TStructure.t (C := FlU)).truncGE 0 ⋙
      (DerivedCategory.TStructure.t (C := FlU)).truncLE 1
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
      (signedDual : dual ≅ truncDual.obj (Dslice.obj (op conormal))),
      isDerivedDualBaseChangeIso U V R T v rEt rFl vSlice square restrictionEt restrictionFl L
        restriction ∧
      isSignedTwoTermDualComparison U V R T vSlice dFl signedDual ∧
      ∀ (δ : dual ⟶ truncDual.obj dual) (θ : dual ⟶ Dslice.obj (op conormal)),
        δ ≫ ((DerivedCategory.TStructure.t (C := FlU)).truncLEι 1).app
            (((DerivedCategory.TStructure.t (C := FlU)).truncGE 0).obj dual) =
          ((DerivedCategory.TStructure.t (C := FlU)).truncGEπ 0).app dual →
        signedDual.hom = δ ≫ truncDual.map θ →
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
    Dglobal Dslice truncDual dual R₁ pulledL chosenDual dualComparison
  delta normalChartPicardRoof at h
  obtain ⟨hDual, hRep, e, restriction, signedDual, -, -, hbc, hsd, -, truncation, roof, toDual,
    toRestriction, htr, -, -, hroof, left, right, dualComparison, restrictionComparison, hF, hG,
    hW, Fd, Fr, hFd, hFr, hcomp, -, -⟩ := h
  refine ⟨hRep, restriction, signedDual, hbc, hsd, ?_⟩
  intro δ θ hδ hθ σ hσ γ hγ Θ hΘ W y
  subst hFd hFr hcomp
  have hroof' := roof_regroup (cochainDoubleFunctor FlU 0 ⋙ DerivedCategory.Q) (Φ := truncDual)
    toDual hDual toRestriction hroof hθ
  obtain ⟨e', he', hr⟩ := exists_restricted_truncation V T Krep σ hσ
  rw [← he'] at hG
  have hγ' : (Iso.refl ((goodTruncationArrow _).obj additiveComplex)).hom.right ≫
      cokernel.π ((goodTruncationArrow _).obj additiveComplex).hom ≫ γ = _ :=
    (Category.id_comp _).trans hγ
  exact quotientObjectValue_of_chart_roof sliceModules forget forgetGlobal σ Krep _ toDual
    toRestriction htr δ hδ (θ ≫ Dslice.map chart.conormalMap.op ≫ restriction.hom) hroof'
    (Iso.refl _) hr hF hG W (hW W).1 (hW W).2.1 (hW W).2.2.1 γ hγ' Θ hΘ y

end HodgeAtoms.Stack
