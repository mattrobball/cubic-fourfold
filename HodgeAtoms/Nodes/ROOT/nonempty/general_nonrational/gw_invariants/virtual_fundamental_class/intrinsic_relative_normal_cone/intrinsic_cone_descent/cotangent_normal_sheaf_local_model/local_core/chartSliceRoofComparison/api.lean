module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardNormalizedSlice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalizedSlicePushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalizedSliceModel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalizedSliceMu.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalizedSliceRoof
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.sliceInverseProperties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.chosen_props
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.sliceTransitivity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.conormalTruncation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.section_order_chart_slice_comparison_normalized
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward.choice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_complex_public.DmStackDualComplex.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.joint_monoidal_assignment.composition_modification
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.joint_monoidal_assignment.identity_modification

import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.IsIsomorphic
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardLinear
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardDerivedSlice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.selectedPushforwardStackCoherence.components.api
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option backward.isDefEq.respectTransparency false in
theorem truncationSlicePushforwardIso {C : Type 1} [SmallCategory C]
    {J : GrothendieckTopology C} (O : Sheaf J CommRingCat.{1}) (q : C)
    [J.HasSheafCompose (forget₂ CommRingCat.{1} RingCat.{1})]
    [(J.over q).HasSheafCompose (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasWeakSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasWeakSheafify (J.over q) AddCommGrpCat.{1}] [(J.over q).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [∀ W : Over q, HasWeakSheafify ((J.over q).over W) (Type 1)]
    [∀ W : Over q, ((J.over q).over W).WEqualsLocallyBijective (Type 1)]
    [∀ W : C, HasWeakSheafify (J.over W) (Type 1)]
    [∀ W : C, (J.over W).WEqualsLocallyBijective (Type 1)]
    (trunc : Arrow (SheafOfModules.{1} (ringCatSheaf O)))
    (globalPicardTrunc : Arrow (Sheaf J AddCommGrpCat.{1}))
    (truncComparison : (SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj trunc ≅ globalPicardTrunc) :
    let OU := O.over q
    let forget := SheafOfModules.toSheaf (ringCatSheaf OU)
    let forgetGlobal := SheafOfModules.toSheaf (ringCatSheaf O)
    let PicRestriction := (Over.forget q).op.toPseudofunctor.comp
      (abelianQuotientStack J globalPicardTrunc.left globalPicardTrunc.right globalPicardTrunc.hom)
    let sliceModules := SheafOfModules.overFunctor.{1} (ringCatSheaf O) q
    let truncKU := sliceModules.mapArrow.obj trunc
    let adT := forget.mapArrow.obj truncKU
    let Qrestriction := abelianQuotientStack (J.over q) adT.left adT.right adT.hom
    let sliceAb := J.overPullback AddCommGrpCat.{1} q
    let restrictedTruncComparison : adT ≅ sliceAb.mapArrow.obj globalPicardTrunc :=
      sliceAb.mapArrow.mapIso truncComparison
    let sliceR : PicRestriction.StrongTrans
        (abelianQuotientStack (J.over q) (sliceAb.mapArrow.obj globalPicardTrunc).left
          (sliceAb.mapArrow.obj globalPicardTrunc).right
          (sliceAb.mapArrow.obj globalPicardTrunc).hom) :=
      abelianQuotientStackSliceRestriction J globalPicardTrunc.left
        globalPicardTrunc.right globalPicardTrunc.hom q
    let pushTransInv : (abelianQuotientStack (J.over q)
          (sliceAb.mapArrow.obj globalPicardTrunc).left
          (sliceAb.mapArrow.obj globalPicardTrunc).right
          (sliceAb.mapArrow.obj globalPicardTrunc).hom).StrongTrans Qrestriction :=
      selectedPushforwardStackCoherence J q
        (sliceAb.mapArrow.obj globalPicardTrunc).hom adT.hom
        restrictedTruncComparison.inv.left restrictedTruncComparison.inv.right
        restrictedTruncComparison.inv.w.symm
    let t := forgetGlobal.mapArrow.obj trunc
    let back := (Over.forget q).op.toPseudofunctor.whiskerLeft
      (additiveQuotientPushforward J truncComparison.inv).toStrongTrans
    let restriction : (Over.forget q).op.toPseudofunctor.comp
        (abelianQuotientStack J t.left t.right t.hom) ⟶ Qrestriction :=
      abelianQuotientStackSliceRestriction J t.left t.right t.hom q
    Nonempty (back ≫ restriction ≅
      Pseudofunctor.StrongTrans.vcomp sliceR pushTransInv) := by
  exact (additiveQuotientPushforward_sliceInverse q truncComparison).2.1

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- A scalar Picard roof and its restricted inverse induce a linear equivalence
of slice quotients representing the prescribed dual map. -/
structure ChartSliceRoofConclusion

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
    [HasSheafify (K.over V) AddCommGrpCat.{1}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [∀ W : Over V, HasWeakSheafify ((K.over V).over W) (Type 1)]
    [∀ W : Over V, ((K.over V).over W).WEqualsLocallyBijective (Type 1)]
    [∀ W : D, HasWeakSheafify (K.over W) (Type 1)]
    [∀ W : D, (K.over W).WEqualsLocallyBijective (Type 1)]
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
    (eFl : rFl.geometric.L ≅ K.overPullback (Type 1) V)
    (hStruct :
      (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification rFl.geometric).hom.app T ≫
        (sheafCompose (K.over V) (forget CommRingCat.{1})).map rFl.structureMap =
      eFl.hom.app ((sheafCompose K (forget CommRingCat.{1})).obj T)) :
    Prop where
  witness :
    chartSliceRoofData U V R T v rEt rFl vSlice square restrictionEt restrictionFl
      L Krep dFl eFl hStruct →
    let FlU := SheafOfModules.{1} (ringCatSheaf (T.over V))
    let dual := Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ FlU)).map dFl.op)
    let W := SheafOfModules.toSheaf (ringCatSheaf T)
    let additiveK := (W.mapHomologicalComplex (ComplexShape.up ℤ)).obj Krep
    let Pchart := (Over.forget V).op.toPseudofunctor.comp (picardStackOfComplex K additiveK)
    let trunc := (goodTruncationArrow _).obj Krep
    let t := W.mapArrow.obj trunc
    let ad := (SheafOfModules.toSheaf (ringCatSheaf (T.over V))).mapArrow.obj dual
    let Qchart := abelianQuotientStack (K.over V) ad.left ad.right ad.hom
    let EtU := SheafOfModules.{1} (ringCatSheaf (R.over U))
    let res := (SheafOfModules.overFunctor.{1} (ringCatSheaf R) U).mapDerivedCategory (C₁ := SheafOfModules.{1} (ringCatSheaf R)) (C₂ := EtU)
    let LU := res.obj L
    let dEt := (Sheaf.moduleDirectImage vSlice).map dFl
    let pulledL := (Sheaf.ringedToposTotalLeftPullback R T v).obj L
    letI := derived_monoidal_structure T
    let chosenDual := (@ihom _ _ _ pulledL ((derivedSheafMonoidalClosedData T).closed pulledL)).obj (𝟙_ _)
    let conormal := DerivedCategory.Q.obj ((cochainDoubleFunctor EtU (-1)).obj (Arrow.mk dEt))
    ∀ (chart : NormalChartTransitivityData dEt LU)
      (hRep : Krep = (DerivedCategory.Q (C := SheafOfModules.{1} (ringCatSheaf T))).objPreimage
        chosenDual)
      (hM : IsIso ((Sheaf.modulePullbackDirectImageCounit (R.over U) (T.over V) vSlice).app M))
      (hG : IsIso ((Sheaf.modulePullbackDirectImageCounit (R.over U) (T.over V) vSlice).app G))
      (hflat : PreservesFiniteLimits (tensorLeft ((Sheaf.moduleDirectImage vSlice).obj G)))
      (heval : IsIso ((DerivedCategory.TStructure.t.truncLE 1).map
        (derivedDualEvaluation (T.over V) ((cochainDoubleFunctor FlU (-1)).obj (Arrow.mk dFl)))))
      (e : ((DerivedCategory.TStructure.t (C := EtU)).truncGE (-1)).obj LU ≅ conormal)
      (hfact : chart.conormalMap =
        ((DerivedCategory.TStructure.t (C := EtU)).truncGEπ (-1)).app LU ≫ e.hom),
    ∃ s : Qchart ⟶ (Over.forget V).op.toPseudofunctor.comp
        (abelianQuotientStack K t.left t.right t.hom),
      IsLinearQuotientSlice T V trunc dual s ∧
      (∀ Z, (s.app Z).toFunctor.IsEquivalence) ∧
      ∀ (g : (PicardStackDiagram.ofArrow K t).Hom
        (PicardStackDiagram.ofArrow K ((goodTruncationArrow _).obj additiveK))
        (quotientPicardRestriction K _) (quotientPicardRestriction K _))
      (g' : abelianQuotientStack K t.left t.right t.hom ⟶ picardStackOfComplex K additiveK),
      IsAdditiveQuotientPushforward K (goodTruncationArrowMapIso W Krep).hom g →
      HEq g' g.toStrongTrans →
      ∃ (restrictedLinear : StructureSheafLinearPicardStack (K.over V) (T.over V) Pchart)
        (cmp : Qchart ⟶ Pchart),
      Nonempty (cmp ≅ s ≫ (Over.forget V).op.toPseudofunctor.whiskerLeft g') ∧
      normalChartPicardRoof U V R T v rEt rFl vSlice square restrictionEt restrictionFl
        L Krep dFl dual restrictedLinear cmp chart ∧
      isNormalChartSliceComparison U V R T v rEt rFl vSlice square restrictionEt restrictionFl
        L Krep dFl dual s chart

theorem chartSliceWhiskerIso {B : Type*} [Bicategory B] {A X Y : B}
    {l : A ⟶ X} {r : A ⟶ Y} {u v : X ⟶ Y}
    (e : Nonempty (l ≫ v ≅ r)) (h : Nonempty (u ≅ v)) : Nonempty (l ≫ u ≅ r) :=
  ⟨(Bicategory.whiskerLeftIso l h.some).trans e.some⟩

theorem chartSliceCancelIso {B : Type*} [Bicategory B] {A X Y Z : B}
    (d : A ⟶ X) (f : X ⟶ Y) {g : Y ⟶ Z} {r : Z ⟶ X} {u u2 : Y ⟶ X}
    (h : Nonempty (g ≫ r ≅ u)) (e : Nonempty (f ≫ u2 ≅ 𝟙 X)) (heq : u2 = u) :
    Nonempty ((d ≫ f ≫ g) ≫ r ≅ d) :=
  ⟨((Bicategory.associator d (f ≫ g) r).trans
    (Bicategory.whiskerLeftIso d (Bicategory.associator f g r))).trans
    ((Bicategory.whiskerLeftIso d (Bicategory.whiskerLeftIso f (h.some ≪≫ eqToIso heq.symm))).trans
      ((Bicategory.whiskerLeftIso d e.some).trans (Bicategory.rightUnitor d)))⟩

theorem chartSliceComposeIso {B : Type*} [Bicategory B] {A X Y Z : B}
    (d : A ⟶ X) (f : X ⟶ Y) {g : Y ⟶ Z} {r : Z ⟶ Y}
    (h : Nonempty (g ≫ r ≅ 𝟙 Y)) :
    Nonempty (d ≫ f ≅ (d ≫ f ≫ g) ≫ r) :=
  ⟨((Bicategory.rightUnitor (d ≫ f)).symm.trans
    (Bicategory.whiskerLeftIso (d ≫ f) h.some).symm).trans
    (((Bicategory.associator d f (g ≫ r)).trans
      (Bicategory.whiskerLeftIso d (Bicategory.associator f g r).symm)).trans
      (Bicategory.associator d (f ≫ g) r).symm)⟩

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- A scalar Picard roof and its restricted inverse induce a linear equivalence
of slice quotients representing the prescribed dual map. -/
theorem chartSliceRoofComparison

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
    [HasSheafify (K.over V) AddCommGrpCat.{1}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [∀ W : Over V, HasWeakSheafify ((K.over V).over W) (Type 1)]
    [∀ W : Over V, ((K.over V).over W).WEqualsLocallyBijective (Type 1)]
    [∀ W : D, HasWeakSheafify (K.over W) (Type 1)]
    [∀ W : D, (K.over W).WEqualsLocallyBijective (Type 1)]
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
    (eFl : rFl.geometric.L ≅ K.overPullback (Type 1) V)
    (hStruct :
      (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification rFl.geometric).hom.app T ≫
        (sheafCompose (K.over V) (forget CommRingCat.{1})).map rFl.structureMap =
      eFl.hom.app ((sheafCompose K (forget CommRingCat.{1})).obj T)) :
    ChartSliceRoofConclusion U V R T v rEt rFl vSlice square restrictionEt restrictionFl
      L Krep dFl eFl hStruct := by
  constructor
  refine fun roof chart hRepRoof hM hG hflat heval e hfact => ?_
  let trunc := (goodTruncationArrow _).obj Krep
  let t := (SheafOfModules.toSheaf (ringCatSheaf T)).mapArrow.obj trunc
  let dual := Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ _)).map dFl.op)
  refine (roof.witness chart hRepRoof hM hG hflat heval e hfact).elim fun restrictedLinear₀ h =>
    h.elim fun cmp₀ h =>
    h.elim fun Fd₀ h =>
    h.elim fun Fr₀ h =>
    h.elim fun φ₀ h =>
    h.elim fun restriction₀ h =>
    h.elim fun signedDual₀ h =>
    h.elim fun truncation₀ h =>
    h.elim fun W₀ h =>
    h.elim fun toDual₀ h =>
    h.elim fun toRestriction₀ h =>
    h.elim fun gl₀ h =>
    h.elim fun gr₀ h =>
    h.elim fun Fr0₀ h =>
    ?_
  have hPicard₀ := h.1
  have hcmpEq := h.2.1
  have hFdCompat₀ := h.2.2.1
  have hFrCompat₀ := h.2.2.2.1
  have hFr0Compat₀ := h.2.2.2.2.1
  have hFrFr0₀ := h.2.2.2.2.2.1
  have hFr0Fr₀ := h.2.2.2.2.2.2.1
  have hFr0eq₀ := h.2.2.2.2.2.2.2.1
  have hFr0Fib₀ := h.2.2.2.2.2.2.2.2.1
  have hFrFib₀ := h.2.2.2.2.2.2.2.2.2.1
  have hFdFib₀ := h.2.2.2.2.2.2.2.2.2.2.1
  have hBase₀ := h.2.2.2.2.2.2.2.2.2.2.2.1
  have hSigned₀ := h.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hTruncCmp₀ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hφeq₀ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlIso₀ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hφrel₀ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hgl₀ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hgr₀ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hSpanIso := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  let ιtrunc := goodTruncationArrowMapIso (SheafOfModules.toSheaf (ringCatSheaf T)) Krep
  let back := (Over.forget V).op.toPseudofunctor.whiskerLeft
    (additiveQuotientPushforward K ιtrunc.inv).toStrongTrans
  let s := Fd₀.toStrongTrans ≫ Fr₀.toStrongTrans ≫ back
  have hi := additiveQuotientPushforward_sliceInverse V ιtrunc
  have hCrux := truncationSlicePushforwardIso T V ((goodTruncationArrow _).obj Krep) _
    (goodTruncationArrowMapIso (SheafOfModules.toSheaf (ringCatSheaf T)) Krep)
  let adT := (SheafOfModules.toSheaf (ringCatSheaf (T.over V))).mapArrow.obj
    ((SheafOfModules.overFunctor.{1} (ringCatSheaf T) V).mapArrow.obj trunc)
  let Qr := abelianQuotientStack (K.over V) adT.left adT.right adT.hom
  have hFrFr0Iso : Nonempty ((show Qr ⟶ Qr from
      Pseudofunctor.StrongTrans.vcomp Fr₀.toStrongTrans Fr0₀.toStrongTrans) ≅ 𝟙 Qr) := by
    obtain ⟨ε, hε, -⟩ := hFrFr0₀
    exact ⟨Pseudofunctor.StrongTrans.isoMk (fun c => @asIso _ _ _ _ (ε.app c) (hε c))
      (fun f => ε.naturality f)⟩
  have hLinearIso := chartSliceCancelIso (X := Qr) (u2 := Fr0₀.toStrongTrans)
    Fd₀.toStrongTrans Fr₀.toStrongTrans hCrux hFrFr0Iso hFr0eq₀
  have hbackFib := hi.1
  have hLinear : IsLinearQuotientSlice T V trunc dual s :=
    ⟨Fd₀, hFdCompat₀, hLinearIso⟩
  have hFib : ∀ V, (s.app V).toFunctor.IsEquivalence := by
    intro V
    haveI : (Fd₀.toStrongTrans.app V).toFunctor.IsEquivalence := hFdFib₀ V.as.unop
    haveI : (Fr₀.toStrongTrans.app V).toFunctor.IsEquivalence := hFrFib₀ V.as.unop
    haveI : (back.app V).toFunctor.IsEquivalence := hbackFib V.as.unop
    change ((Fd₀.toStrongTrans.app V).toFunctor ⋙
      (Fr₀.toStrongTrans.app V).toFunctor ⋙ (back.app V).toFunctor).IsEquivalence
    infer_instance
  refine ⟨s, hLinear, hFib, ?_⟩
  refine fun g g' hg hg' => ?_
  refine ⟨restrictedLinear₀, cmp₀, ?_, hPicard₀, ?_⟩
  · rw [← hcmpEq]
    have hgg : g = additiveQuotientPushforward K ιtrunc.hom :=
      additiveQuotientPushforward_unique K hg (additiveQuotientPushforward_spec K _)
    have hg'eq : g' = (additiveQuotientPushforward K ιtrunc.hom).toStrongTrans := by
      rw [← hgg]
      exact eq_of_heq hg'
    rw [hg'eq]
    exact chartSliceComposeIso Fd₀.toStrongTrans Fr₀.toStrongTrans hi.2.2
  · refine ⟨rfl, φ₀, ?_, ?_⟩
    · exact ⟨hRepRoof, restriction₀, signedDual₀, truncation₀, hBase₀, hSigned₀, hTruncCmp₀,
        hφeq₀⟩
    · rw [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp]
      constructor
      refine ⟨W₀, toDual₀, toRestriction₀, gl₀, gr₀, hlIso₀, hφrel₀, hgl₀, hgr₀, ?_⟩
      have hr := chartSliceWhiskerIso hSpanIso hLinearIso
      exact hr

end HodgeAtoms.Stack.CotangentLocal
