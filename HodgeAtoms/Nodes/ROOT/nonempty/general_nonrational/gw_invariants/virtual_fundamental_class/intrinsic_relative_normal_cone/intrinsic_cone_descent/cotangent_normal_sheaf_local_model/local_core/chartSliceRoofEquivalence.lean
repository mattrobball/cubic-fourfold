module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartSliceRoofComparison.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.conormalTruncation.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.section_order_chart_slice_comparison_normalized
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_five.twoTermEvaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartSliceRoofWitness

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem chartSliceRoofEquivalence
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
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{1} (ringCatSheaf R) U)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{1} (ringCatSheaf R) U)]
    [(SheafOfModules.overFunctor.{1} (ringCatSheaf R) U).Additive]
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{1} (ringCatSheaf T) V)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{1} (ringCatSheaf T) V)]
    [(SheafOfModules.overFunctor.{1} (ringCatSheaf T) V).Additive]
    (L : DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R)))
    (Krep : CochainComplex (SheafOfModules.{1} (ringCatSheaf T)) ℤ)
    {M G : SheafOfModules.{1} (ringCatSheaf (T.over V))} (dFl : M ⟶ G)
    (eEt : rEt.geometric.L ≅ J.overPullback (Type 1) U)
    (eFl : rFl.geometric.L ≅ K.overPullback (Type 1) V)
    (chart :
    let EtU := SheafOfModules.{1} (ringCatSheaf (R.over U))
    let res := (SheafOfModules.overFunctor.{1} (ringCatSheaf R) U).mapDerivedCategory (C₁ := SheafOfModules.{1} (ringCatSheaf R)) (C₂ := EtU)
    let LU := res.obj L
    let dEt := (Sheaf.moduleDirectImage vSlice).map dFl
    NormalChartTransitivityData dEt LU)
    (hEt : (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification rEt.geometric).hom.app R ≫
        (sheafCompose (J.over U) (forget CommRingCat.{1})).map rEt.structureMap =
      eEt.hom.app ((sheafCompose J (forget CommRingCat.{1})).obj R))
    (hFl : (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification rFl.geometric).hom.app T ≫
        (sheafCompose (K.over V) (forget CommRingCat.{1})).map rFl.structureMap =
      eFl.hom.app ((sheafCompose K (forget CommRingCat.{1})).obj T)) :
    let pulledL := (Sheaf.ringedToposTotalLeftPullback R T v).obj L
    letI := derived_monoidal_structure T
    let chosenDual := (@ihom _ _ _ pulledL ((derivedSheafMonoidalClosedData T).closed pulledL)).obj (𝟙_ _)
    ∀ (hRep : Krep = (DerivedCategory.Q (C := SheafOfModules.{1} (ringCatSheaf T))).objPreimage
        chosenDual)
      (hM : IsIso ((Sheaf.modulePullbackDirectImageCounit (R.over U) (T.over V) vSlice).app M))
      (hG : IsIso ((Sheaf.modulePullbackDirectImageCounit (R.over U) (T.over V) vSlice).app G)),
    SheafOfModules.isFiniteLocallyFree (ringCatSheaf (T.over V)) G →
    SheafOfModules.isFiniteLocallyFree (ringCatSheaf (R.over U))
      ((Sheaf.moduleDirectImage vSlice).obj G) →
    let FlU := SheafOfModules.{1} (ringCatSheaf (T.over V))
    let dual := Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ FlU)).map
      (@Quiver.Hom.op FlU (@ReflQuiver.toQuiver FlU (@catToReflQuiver FlU
        SheafOfModules.instCategory)) M G dFl))
    let W := SheafOfModules.toSheaf (ringCatSheaf T)
    let trunc := (goodTruncationArrow _).obj Krep
    let t := W.mapArrow.obj trunc
    let ad := (SheafOfModules.toSheaf (ringCatSheaf (T.over V))).mapArrow.obj dual
    let Qchart := abelianQuotientStack (K.over V) ad.left ad.right ad.hom
    ∃ s : Qchart ⟶ (Over.forget V).op.toPseudofunctor.comp
        (abelianQuotientStack K t.left t.right t.hom),
      IsLinearQuotientSlice T V trunc dual s ∧
      (∀ Z, (s.app Z).toFunctor.IsEquivalence) ∧
      ChartSliceRoofWitness U V R T v rEt rFl vSlice square L Krep dFl eEt eFl chart s := by
  refine fun hRep hM hG hGflf hGdirectflf => ?_
  obtain ⟨e, hfact⟩ := chart.transitivityComparison.exists_truncation_iso
  obtain ⟨ρEt, hρEt⟩ := IntegralSubstack.exists_isNormalizedSliceRestriction R U rEt eEt hEt
  obtain ⟨ρFl, hρFl⟩ := IntegralSubstack.exists_isNormalizedSliceRestriction T V rFl eFl hFl
  have roof := exists_normalChartPicardRoof_data U V R T v rEt rFl vSlice square
    ρEt ρFl L Krep dFl eFl hFl
  have hc := chartSliceRoofComparison U V R T v rEt rFl vSlice square
    ρEt ρFl L Krep dFl eFl hFl
  have heval := isIso_truncLE_derivedDualEvaluation (T.over V) dFl hGflf
  have hflat := (Sheaf.isFiniteLocallyFree_flat _ _ hGdirectflf).1
  refine (hc.witness roof chart hRep hM hG hflat heval e hfact).elim fun s hs => ?_
  exact ⟨s, hs.1, hs.2.1, ⟨ρEt, ρFl, hρEt, hρFl, hs.2.2⟩⟩

end HodgeAtoms.Stack.CotangentLocal
