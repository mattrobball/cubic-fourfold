module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.reference_novikov_commutation.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.reference_novikov_commutation.external_cup_slide_rat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.reference_novikov_commutation.contracted_point_equalizer
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_evaluation_cycle.api
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_chow_support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power_projective_integral
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback

import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward
open scoped Classical DirectSum

namespace HodgeAtoms

/-- For a proper map `f : Y -> B` contracted on an effective numerical curve class `d`, a
pulled-back rational degree-two class slides between marked insertions in the numerical
descendant correlator over `d`. -/
theorem descendantCorrelators_snd_slide
    (Y B : SmoothProjectiveComplexVariety)
    (f : Y.over ⟶ B.over) [IsProper f.left]
    (hbase : f.left ≫ B.structureMap = Y.structureMap)
    (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap)
    (hd : properNumericalCurvePushforward f.left hbase d.val = 0)
    (b : Fin n → ℕ) (i j : Fin n) (hij : i ≠ j)
    (u : (TopCat.of (ComplexPoint B.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2)
    (ins : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ)
    (x y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ) :
    (descendantCorrelators Y n b).2 d
        (Function.update (Function.update ins i
          (ordinaryCohomologyPullback ℚ (Point.continuousMap f) (DirectSum.of _ 2 u) * x)) j y) =
      (descendantCorrelators Y n b).2 d
        (Function.update (Function.update ins i x) j
          (ordinaryCohomologyPullback ℚ (Point.continuousMap f) (DirectSum.of _ 2 u) * y)) := by
  classical
  let TB : TopCat.{0} := TopCat.of (ComplexPoint B.over)
  let TY : TopCat.{0} := TopCat.of (ComplexPoint Y.over)
  let U : OrdinaryCohomologyRing (ComplexPoint B.over) ℚ :=
    DirectSum.of (fun q : ℕ => ↥(TB.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q))
      2 u
  let hTop : TY ⟶ TB := complexAnalytification.map f
  let p : OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ :=
    ordinaryCohomologyPullback ℚ hTop.hom U
  let αL : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ :=
    Function.update (Function.update ins i (p * x)) j y
  let αR : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ :=
    Function.update (Function.update ins i x) j (p * y)
  have hp_def : p = ordinaryCohomologyPullback ℚ (Point.continuousMap f)
      (DirectSum.of _ 2 u) := rfl
  change (descendantCorrelators Y n b).2 d αL = (descendantCorrelators Y n b).2 d αR
  have huU : ∀ q, q ≠ 2 → U q = 0 := by
    intro q hq
    exact DirectSum.of_eq_of_ne (β := fun q : ℕ =>
      ↥(TB.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q)) 2 q u hq
  rw [descendantNumericalCorrelator_eq_sum, descendantNumericalCorrelator_eq_sum]
  apply Finset.sum_congr rfl
  intro β hβfin
  have hβ : β ∈ representedStableMapHomologyClasses Y.over d := by
    simpa only [Set.Finite.mem_toFinset] using hβfin
  by_cases hneg : descendantCycleDim Y n b β < 0
  · rw [descendantCorrelators_one_apply_neg Y n b β αL hneg,
      descendantCorrelators_one_apply_neg Y n b β αR hneg]
  · have hnonneg : 0 ≤ descendantCycleDim Y n b β := le_of_not_gt hneg
    obtain ⟨kdim, hdim⟩ : ∃ k : ℕ, descendantCycleDim Y n b β = Int.ofNat k :=
      ⟨(descendantCycleDim Y n b β).toNat, (Int.toNat_of_nonneg hnonneg).symm⟩
    rw [descendantCorrelators_one_apply_ofNat Y n b β αL kdim hdim,
      descendantCorrelators_one_apply_ofNat Y n b β αR kdim hdim,
      descendantCycleClass_eq_projectiveCycleClass Y n b β kdim hdim]
    let M := stableMapDMRealization Y n β
    let P := schemePower Y.over n
    let TYn : TopCat.{0} := TopCat.of (ComplexPoint P)
    let projTop : Fin n → (TYn ⟶ TY) := HodgeAtoms.Stack.schemePowerProjTop Y.over n
    let γL : TYn.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * kdim) :=
      DirectSum.component ℚ ℕ
        (fun r => ↥(TYn.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r))
        (2 * kdim) (externalCupProduct ℚ n projTop αL)
    let γR : TYn.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * kdim) :=
      DirectSum.component ℚ ℕ
        (fun r => ↥(TYn.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r))
        (2 * kdim) (externalCupProduct ℚ n projTop αR)
    have hYnProps := schemePower_projective_integral Y n
    let : AlgebraicGeometry.IsIntegral P.left := hYnProps.1
    let : IsLocallyNoetherian P.left := hYnProps.2.1
    let : IsProjective P.hom := hYnProps.2.2.1
    let : LocallyOfFiniteType P.hom := hYnProps.2.2.2.1
    let : IsSeparated P.hom := hYnProps.2.2.2.2.1
    let : QuasiCompact P.hom := hYnProps.2.2.2.2.2
    letI : P.left.Over (Spec (.of ℂ)) := ⟨P.hom⟩
    let : LocallyOfFiniteType (P.left ↘ Spec (.of ℂ)) := hYnProps.2.2.2.1
    obtain ⟨_, _, hMft, hMdm, hMsep, hMprop⟩ :=
      stableMapDMRealization_properties.{0} Y n β
    have hM : IsSeparatedDMFiniteType M := ⟨hMdm, hMsep, hMft⟩
    have hP : IsSeparatedDMFiniteType (schemeOverStack P) := schemeStackOver_dm_ft P
    let ev := evaluationProductMorphism Y n β
    have hEv : IsProperMorphismDMStacks hM hP ev :=
      properDMStack_hom_isProper hM hP hMprop ev
    obtain ⟨ι, hιfin, q, V, k, w, hlift, hz⟩ :=
      projectiveCycleClass_chowProperPushforward_eq_sum hM P hP ev hEv kdim
        (descendantPsiCapClass Y n β b (kdim : ℤ))
    change mixedKroneckerPairing ℚ TYn (2 * kdim) γL _ =
      mixedKroneckerPairing ℚ TYn (2 * kdim) γR _
    dsimp only at hz
    refine (congrArg (mixedKroneckerPairing ℚ TYn (2 * kdim) γL) hz).trans
      (Eq.trans ?_ (congrArg (mixedKroneckerPairing ℚ TYn (2 * kdim) γR) hz).symm)
    let Z := fun l => q l • AlgebraicTopology.Singular.homologyMap ℚ (2 * kdim)
      (complexAnalytification.map (k l)) (w l)
    let L := mixedKroneckerPairing ℚ TYn (2 * kdim) γL
    let R := mixedKroneckerPairing ℚ TYn (2 * kdim) γR
    refine (map_sum L Z Finset.univ).trans (Eq.trans ?_ (map_sum R Z Finset.univ).symm)
    apply Finset.sum_congr rfl
    intro l _
    let z := AlgebraicTopology.Singular.homologyMap ℚ (2 * kdim)
      (complexAnalytification.map (k l)) (w l)
    refine (L.map_smul (q l) z).trans (Eq.trans ?_ (R.map_smul (q l) z).symm)
    refine congrArg (fun t : ℚ => q l • t) ?_
    have hγ : TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ) (complexAnalytification.map (k l)) (2 * kdim) γL =
        TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ) (complexAnalytification.map (k l)) (2 * kdim) γR := by
      have hcomp_pull : ∀ {X Z : TopCat.{0}} (g : X ⟶ Z) (r : ℕ)
          (z : ⨁ q : ℕ, ↥(Z.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q)),
          TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ) g r
            (DirectSum.component ℚ ℕ
              (fun q => ↥(Z.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q)) r z) =
          DirectSum.component ℚ ℕ
            (fun q => ↥(X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q)) r
            ((ordinaryCohomologyPullback ℚ g.hom).toLinearMap z) := by
        intro X Z g r z
        let pull : ∀ q : ℕ, ↥(Z.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q) →ₗ[ℚ]
            ↥(X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q) :=
          fun q => (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
            (M := ModuleCat.of ℚ ℚ) g q).hom
        have hlin : (ordinaryCohomologyPullback ℚ g.hom).toLinearMap z =
            DirectSum.lmap pull z :=
          LinearMap.congr_fun (ordinaryCohomologyPullback_toLinearMap ℚ g) z
        rw [hlin, ← DirectSum.apply_eq_component ℚ z r,
          ← DirectSum.apply_eq_component ℚ (DirectSum.lmap pull z) r]
        exact (DirectSum.lmap_apply pull z r).symm
      have hgh : (complexAnalytification.map (k l) ≫ projTop i) ≫ hTop =
          (complexAnalytification.map (k l) ≫ projTop j) ≫ hTop :=
        contracted_evaluation_product_equality Y B f hbase n d hd β hβ (V l) (k l)
          (hlift l) i j
      have hslide_ext :
          externalCupProduct ℚ n (fun r => complexAnalytification.map (k l) ≫ projTop r) αL =
            externalCupProduct ℚ n
              (fun r => complexAnalytification.map (k l) ≫ projTop r) αR :=
        externalCupProduct_slide_of_pullback_eq_rat n
          (fun r => complexAnalytification.map (k l) ≫ projTop r) hTop i j hij hgh U huU
          ins x y
      let g := complexAnalytification.map (k l)
      let comp := DirectSum.component ℚ ℕ
        (fun q => ↥((TopCat.of (ComplexPoint (V l))).singularCohomology
          (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q)) (2 * kdim)
      have htotal := (externalCupProduct_precomp ℚ g n projTop αL).symm.trans
        (hslide_ext.trans (externalCupProduct_precomp ℚ g n projTop αR))
      exact (hcomp_pull g (2 * kdim) (externalCupProduct ℚ n projTop αL)).trans
        ((congrArg comp htotal).trans
          (hcomp_pull g (2 * kdim) (externalCupProduct ℚ n projTop αR)).symm)
    exact (mixedKroneckerPairing_naturality ℚ (complexAnalytification.map (k l)) (2 * kdim)
        γL (w l)).symm.trans ((congrArg (fun u => mixedKroneckerPairing ℚ
          (TopCat.of (ComplexPoint (V l))) (2 * kdim) u (w l)) hγ).trans
          (mixedKroneckerPairing_naturality ℚ (complexAnalytification.map (k l))
            (2 * kdim) γR (w l)))

end HodgeAtoms
