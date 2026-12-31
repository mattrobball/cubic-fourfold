module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_refinement_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement_public.relativeDmCotangentCommonRefinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "SmallRing" P:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

set_option backward.isDefEq.respectTransparency false in
/-- On an étale chart of a smooth base change of `p : h_P → S`, the descended
cotangent comparison morphism is invertible in the small étale derived category. -/
@[blueprint "smooth_chart_absolute_derivation_m_iso.cotangent_descent_is_iso"]
theorem smoothChartCotangentDescentIsIso
    {S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    {P : Scheme.{u}} (p : StackInGroupoids.Hom (schemeStack P) S)
    (hP : IsDeligneMumford (schemeStack P))
    (A : RelativeDmCotangentPresentation p)
    [locP : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P)))]
    (V : Scheme.{u}) (v : StackInGroupoids.Hom (schemeStack V) S)
    (hv : IsRepresentableWith (HoldsViaSome @Smooth) v)
    (Q : Scheme.{u})
    [locQ : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Q)))]
    (chart : StackInGroupoids.Hom (schemeStack Q) (twoFibreProductStack p v))
    (hchart : IsRepresentableWith (HoldsViaSome @Etale) chart)
    (r : Q ⟶ P) (s : Q ⟶ V)
    (er : chart ≫ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p v) ≅ schemeStackMap r)
    (es : chart ≫ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p v) ≅ schemeStackMap s)
    (AQ : RelativeDmCotangentPresentation (schemeStackMap s)) :
    let hQ : IsDeligneMumford (schemeStack Q) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Q)
    let hV : IsDeligneMumford (schemeStack V) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V)
    let hA := hV.isAlgebraicStack
    let pQ := schemeStackMap s
    let ρ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p v
    let τ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p v
    let comm := @chartSquareCell (schemeStack Q).toSchPseudofunctor
      (twoFibreProductStack p v).toSchPseudofunctor (schemeStack P).toSchPseudofunctor
      (schemeStack V).toSchPseudofunctor S.toSchPseudofunctor
      chart ρ τ p v (schemeStackMap r) pQ (twoFibreProductComm.{u, u + 1} p v) er es
    IsIso ((@RelativeDmCotangentDescent (schemeStack P) S (schemeStack Q) (schemeStack V)
      hP hQ hS hA p pQ (schemeStackMap r) v comm A AQ locP locQ).val) := by
  intro hQ hV hA pQ ρ τ comm
  obtain ⟨B, ⟨Pmap⟩, Qmap, hQflat, hQet⟩ :=
    relativeDmCotangentCommonRefinement A AQ (schemeStackMap r) v comm
  have : AlgebraicGeometry.Flat Qmap.baseMap := hQflat
  have : IsIso (Qmap.cotangentMap hQ hQ hA hA) :=
    relativeDmCotangentRefinement_isIso Qmap hQet hQ hA
  let v' : (schemeStack V).toSchPseudofunctor ⟶ S.toSchPseudofunctor := v
  let pQ' : (schemeStack Q).toSchPseudofunctor ⟶ (schemeStack V).toSchPseudofunctor := pQ
  let e_chart :=
    Bicategory.associator (B := SchPseudofunctor.{u}) chart ρ p ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) chart (twoFibreProductComm.{u, u + 1} p v) ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{u}) chart τ v).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) es v
  have hcompat :
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) er.symm p ≪≫ e_chart =
        comm ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) pQ' (Iso.refl v') := by
    apply Iso.ext
    have hwl : (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) pQ' (Iso.refl v')).hom =
        𝟙 (pQ' ≫ v') := Bicategory.whiskerLeft_id pQ' v'
    have hR : (comm ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) pQ' (Iso.refl v')).hom =
        comm.hom := by
      rw [Iso.trans_hom, hwl]
      exact Category.comp_id comm.hom
    rw [hR]
    simp only [comm, chartSquareCell, e_chart, Iso.trans_hom]
  let Pchart := Pmap.transport er.symm (Iso.refl v') e_chart hcompat
  have hTB := relativeDmCotangentChart_totalBaseChangeIsIso hP hS v hv hQ hA chart hchart s es Pchart
  have hPchartIso :
      IsIso ((Pmap.transport er.symm (Iso.refl v') e_chart hcompat).cotangentMap hP hQ hS hA) :=
    Pchart.cotangentMap_isIso_of_totalBaseChangeIsIso hP hQ hS hA hTB
  have htrans := RelativeDmCotangentPresentationMap.cotangentMap_transport
    hP hQ hS hA Pmap er.symm (Iso.refl v') e_chart hcompat
  rw [htrans] at hPchartIso
  have : IsIso (Pmap.cotangentMap hP hQ hS hA) :=
    IsIso.of_isIso_comp_left
      ((dmEtaleDerivedTwoMorphism hP hQ er.symm).inv.app (A.cotangentObject hP hS))
      (Pmap.cotangentMap hP hQ hS hA)
  have href := relativeDmCotangentDescent_refinement (hX := hP) (hX' := hQ) (hS := hS) (hS' := hA)
    (g := schemeStackMap r) (h := v) (e := comm) (A := A) (A' := AQ) B Pmap Qmap
  have : IsIso ((@RelativeDmCotangentDescent (schemeStack P) S (schemeStack Q) (schemeStack V)
      hP hQ hS hA p pQ (schemeStackMap r) v comm A AQ locP locQ).val ≫
      ((dmDerivedPullbackIdentityIso (schemeStack Q) hQ).inv.app (AQ.cotangentObject hQ hA) ≫
        Qmap.cotangentMap hQ hQ hA hA)) := by
    rw [href]
    infer_instance
  exact IsIso.of_isIso_comp_right _
    ((dmDerivedPullbackIdentityIso (schemeStack Q) hQ).inv.app (AQ.cotangentObject hQ hA) ≫
      Qmap.cotangentMap hQ hQ hA hA)

end HodgeAtoms.Stack
