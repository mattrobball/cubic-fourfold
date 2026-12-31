module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_support
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.classes
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_component
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_form
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_component_value
import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransportHom.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreLoopParameter.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreLoopParameter
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_polynomial
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback_comp
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.borelToTorusPullback.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelComparison_existsUnique
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.parameter
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.character_class_additive.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.section.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelMap.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelMap.cohomology_api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.classes.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.lift_public.seidelRestrictInfinity.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection.api
import TauCeti.AlgebraicTopology.Cohomology.Cup.Ring
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.unit_pullback_compat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.infinity_self_restriction

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "F[" X ", " I "]" => ComplexPoint (W[X, I]).over
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "L[" X ", " I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ
local notation "Zc[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "Pt" => Spec (CommRingCat.of ℂ)
local notation "pt₀" => Over.mk (𝟙 Pt)
local notation "evAt[" Y ", " f ", " j "]" =>
  (f).toStableMap.obj.of.obj.ev (j) ≫ Limits.pullback.fst (Y).structureMap (𝟙 Pt)
local notation "Fc[" g ", " j "]" =>
  seidelMasterComponent g ((![MasterFixedComponent.X, .Z, .Xt] : Fin 3 → MasterFixedComponent) j)
attribute [local instance high] SubMulAction.mulAction

/-- The scaled-character pullback fixes ordinary classes under the unit-torus comparison. -/
theorem torusBorelPullback_zpow_ordinaryToBorel (F : SmoothProjectiveComplexVariety)
    [MulAction ℂˣ (ComplexPoint F.over)] [ContinuousSMul ℂˣ (ComplexPoint F.over)]
    (htriv : ∀ (t : ℂˣ) (x : ComplexPoint F.over), t • x = x) (k c₁ c₂ : ℤ)
    (a : OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) :
    letI := unitTorusAction (ComplexPoint F.over)
    letI : ContinuousSMul (Unit → ℂˣ) (ComplexPoint F.over) :=
      ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
    torusBorelPullback (MonoidHom.pi fun _ : Unit =>
        (zpowGroupHom (c₁ - k * c₂)).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
      (continuous_pi fun _ : Unit => (continuous_apply ()).zpow _)
      (ContinuousMap.id (ComplexPoint F.over)) (fun t y => by change (t ()) • y = ((t ()) ^ (c₁ - k * c₂)) • y; rw [htriv, htriv])
      ((unitTorusBorelComparison_existsUnique (ComplexPoint F.over)).choose
        (ordinaryToBorelCohomology (ComplexPoint F.over) htriv a)) =
    (unitTorusBorelComparison_existsUnique (ComplexPoint F.over)).choose
      (ordinaryToBorelCohomology (ComplexPoint F.over) htriv a) := by
  letI := unitTorusAction (ComplexPoint F.over)
  letI : ContinuousSMul (Unit → ℂˣ) (ComplexPoint F.over) :=
    ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
  induction a using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | of kk b =>
    have hord : ordinaryToBorelCohomology (ComplexPoint F.over) htriv
        (DirectSum.of (fun q => ((TopCat.of (ComplexPoint F.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q : Type)) kk b) =
      DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint F.over) q : Type)) kk
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (finiteModelProjection (ComplexPoint F.over) htriv kk) kk).hom b) :=
      ordinaryToBorelCohomology_apply_of (ComplexPoint F.over) htriv kk b
    rw [hord]
    set oc : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint F.over) kk :=
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      (finiteModelProjection (ComplexPoint F.over) htriv kk) kk).hom b with hoc
    have hpure : (unitTorusBorelComparison_existsUnique (ComplexPoint F.over)).choose
          (DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint F.over) q : Type)) kk oc) ∈
        torusBorelDegree Unit (ComplexPoint F.over) (kk : ℤ) := by
      rw [torusBorelDegree_mem_iff]
      intro m r hr
      by_cases hm : kk ≤ m
      · have h1 := (unitTorusBorelComparison_existsUnique (ComplexPoint F.over)).choose_spec.1 kk oc m hm
        have h2 := congrArg (fun c => c r) h1
        rw [Stack.ordinaryCohomologyPullback_apply, DirectSum.of_eq_of_ne kk r _ (fun h => hr (congrArg (fun n : ℕ => (n : ℤ)) h))] at h2
        exact h2.trans (map_zero _)
      · have hmk : m ≤ kk := (not_le.mp hm).le
        have h1 := torusBorelCohomology_pullback_inclusion
          ((unitTorusBorelComparison_existsUnique (ComplexPoint F.over)).choose
            (DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint F.over) q : Type)) kk oc)) hmk
        have h2 := congrArg (fun c => c r) h1
        rw [Stack.ordinaryCohomologyPullback_apply] at h2
        have h3 := congrArg (fun c => c r)
          ((unitTorusBorelComparison_existsUnique (ComplexPoint F.over)).choose_spec.1 kk oc kk le_rfl)
        rw [Stack.ordinaryCohomologyPullback_apply, DirectSum.of_eq_of_ne kk r _ (fun h => hr (congrArg (fun n : ℕ => (n : ℤ)) h))] at h3
        rw [← h2, h3]
        simp
    have hpurePB : torusBorelPullback (MonoidHom.pi fun _ : Unit =>
          (zpowGroupHom (c₁ - k * c₂)).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
        (continuous_pi fun _ : Unit => (continuous_apply ()).zpow _)
        (ContinuousMap.id (ComplexPoint F.over)) (fun t y => by change (t ()) • y = ((t ()) ^ (c₁ - k * c₂)) • y; rw [htriv, htriv])
        ((unitTorusBorelComparison_existsUnique (ComplexPoint F.over)).choose
          (DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint F.over) q : Type)) kk oc)) ∈
        torusBorelDegree Unit (ComplexPoint F.over) (kk : ℤ) :=
      torusBorelPullback_mem_torusBorelDegree _ _ _ _ hpure
    apply Subtype.ext
    funext n
    obtain ⟨N, hNk, hnN⟩ : ∃ N, kk ≤ N ∧ n ≤ N := ⟨max kk n, le_max_left _ _, le_max_right _ _⟩
    have hstabN : (borelStabilityEquiv (ModuleCat.of ℂ ℂ) (ComplexPoint F.over) kk N hNk).symm oc =
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (finiteModelProjection (ComplexPoint F.over) htriv N) kk).hom b := by
      apply (borelStabilityEquiv (ModuleCat.of ℂ ℂ) (ComplexPoint F.over) kk N hNk).injective
      rw [LinearEquiv.apply_symm_apply, borelStabilityEquiv_apply]
      have hmap : finiteModelInclusion (ComplexPoint F.over) kk N hNk ≫
          finiteModelProjection (ComplexPoint F.over) htriv N =
          finiteModelProjection (ComplexPoint F.over) htriv kk := by
        ext x
        refine Quotient.inductionOn x fun ⟨e, y⟩ => ?_
        change Over.Hom.left ((finiteModelProjection (ComplexPoint F.over) htriv N)
            ((finiteModelInclusion (ComplexPoint F.over) kk N hNk) (TauCeti.BalancedProduct.mk ℂˣ e y))) =
          Over.Hom.left ((finiteModelProjection (ComplexPoint F.over) htriv kk)
            (TauCeti.BalancedProduct.mk ℂˣ e y))
        rw [finiteModelInclusion_mk, finiteModelProjection_mk, finiteModelProjection_mk]
      have h2 := congrArg (fun g => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
        (k := ℂ) (M := ModuleCat.of ℂ ℂ) g kk).hom b) hmap
      simp only [TopCat.singularCohomologyMap_comp, ModuleCat.hom_comp,
        LinearMap.comp_apply] at h2
      rw [hoc]
      exact h2.symm
    have hspec := torusBorelPullback_spec (MonoidHom.pi fun _ : Unit =>
        (zpowGroupHom (c₁ - k * c₂)).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
      (continuous_pi fun _ : Unit => (continuous_apply ()).zpow _)
      (ContinuousMap.id (ComplexPoint F.over)) (fun t y => by change (t ()) • y = ((t ()) ^ (c₁ - k * c₂)) • y; rw [htriv, htriv])
      ((unitTorusBorelComparison_existsUnique (ComplexPoint F.over)).choose
        (DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint F.over) q : Type)) kk oc)) N
    have hmapeq : torusBorelRoofTarget (MonoidHom.pi fun _ : Unit =>
          (zpowGroupHom (c₁ - k * c₂)).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
        (ContinuousMap.id (ComplexPoint F.over)) (fun t y => by change (t ()) • y = ((t ()) ^ (c₁ - k * c₂)) • y; rw [htriv, htriv]) N ≫
        unitTorusBorelMap (ComplexPoint F.over) N ≫
        finiteModelProjection (ComplexPoint F.over) htriv N =
      torusBorelRoofSource (MonoidHom.pi fun _ : Unit =>
          (zpowGroupHom (c₁ - k * c₂)).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
        (ComplexPoint F.over) N ≫
        unitTorusBorelMap (ComplexPoint F.over) N ≫
        finiteModelProjection (ComplexPoint F.over) htriv N := by
      letI := torusRoofAction (Y := ComplexPoint F.over) (MonoidHom.pi fun _ : Unit =>
        (zpowGroupHom (c₁ - k * c₂)).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ())) N
      ext p
      obtain ⟨v, w, hw⟩ : ∃ (v : TorusVectors Unit N) (w : TorusVectors Unit N × ComplexPoint F.over),
          cast (torusBorelRoof_carrier_eq (MonoidHom.pi fun _ : Unit =>
            (zpowGroupHom (c₁ - k * c₂)).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ())) N) p =
            TauCeti.BalancedProduct.mk (Unit → ℂˣ) v w :=
        TauCeti.BalancedProduct.ind (G := Unit → ℂˣ)
          (motive := fun q => ∃ v w, q = TauCeti.BalancedProduct.mk (Unit → ℂˣ) v w)
          (fun v w => ⟨v, w, rfl⟩) _
      have hp : p = cast (torusBorelRoof_carrier_eq (MonoidHom.pi fun _ : Unit =>
          (zpowGroupHom (c₁ - k * c₂)).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ())) N).symm
          (TauCeti.BalancedProduct.mk (Unit → ℂˣ) v w) := by
        rw [← hw]
        simp [cast_cast]
      rw [hp]
      change Over.Hom.left ((finiteModelProjection (ComplexPoint F.over) htriv N)
          ((unitTorusBorelMap (ComplexPoint F.over) N)
            ((torusBorelRoofTarget (MonoidHom.pi fun _ : Unit =>
                (zpowGroupHom (c₁ - k * c₂)).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
              (ContinuousMap.id (ComplexPoint F.over)) (fun t y => by change (t ()) • y = ((t ()) ^ (c₁ - k * c₂)) • y; rw [htriv, htriv]) N)
              (cast (torusBorelRoof_carrier_eq (MonoidHom.pi fun _ : Unit =>
                (zpowGroupHom (c₁ - k * c₂)).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ())) N).symm
                (TauCeti.BalancedProduct.mk (Unit → ℂˣ) v w))))) =
        Over.Hom.left ((finiteModelProjection (ComplexPoint F.over) htriv N)
          ((unitTorusBorelMap (ComplexPoint F.over) N)
            ((torusBorelRoofSource (MonoidHom.pi fun _ : Unit =>
                (zpowGroupHom (c₁ - k * c₂)).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
              (ComplexPoint F.over) N)
              (cast (torusBorelRoof_carrier_eq (MonoidHom.pi fun _ : Unit =>
                (zpowGroupHom (c₁ - k * c₂)).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ())) N).symm
                (TauCeti.BalancedProduct.mk (Unit → ℂˣ) v w)))))
      rw [torusBorelRoofTarget_cast_mk, torusBorelRoofSource_cast_mk, unitTorusBorelMap_mk,
        unitTorusBorelMap_mk]
      simp only [ContinuousMap.id_apply]
      rw [finiteModelProjection_mk, finiteModelProjection_mk]
    have hstageN : ((torusBorelPullback (MonoidHom.pi fun _ : Unit =>
          (zpowGroupHom (c₁ - k * c₂)).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
        (continuous_pi fun _ : Unit => (continuous_apply ()).zpow _)
        (ContinuousMap.id (ComplexPoint F.over)) (fun t y => by change (t ()) • y = ((t ()) ^ (c₁ - k * c₂)) • y; rw [htriv, htriv])
        ((unitTorusBorelComparison_existsUnique (ComplexPoint F.over)).choose
          (DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint F.over) q : Type)) kk oc))).val N) =
      (((unitTorusBorelComparison_existsUnique (ComplexPoint F.over)).choose
          (DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint F.over) q : Type)) kk oc)).val N) := by
      have hof : DirectSum.of (fun j => ((borelApproximation (ComplexPoint F.over) N).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j : Type)) kk
          ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) (ComplexPoint F.over) kk N hNk).symm oc) =
        ordinaryCohomologyPullback ℂ (finiteModelProjection (ComplexPoint F.over) htriv N).hom
          (DirectSum.of (fun j => ((TopCat.of (ComplexPoint F.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j : Type)) kk b) := by
        rw [hstabN]
        refine DirectSum.ext fun r => ?_
        rw [Stack.ordinaryCohomologyPullback_apply]
        by_cases hr : kk = r
        · subst hr
          rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
        · rw [DirectSum.of_eq_of_ne kk r _ (Ne.symm hr), DirectSum.of_eq_of_ne kk r _ (Ne.symm hr), map_zero]
      have hwN : (((unitTorusBorelComparison_existsUnique (ComplexPoint F.over)).choose
            (DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint F.over) q : Type)) kk oc)).val N) =
          ordinaryCohomologyPullback ℂ (unitTorusBorelMap (ComplexPoint F.over) N).hom
            (DirectSum.of (fun j => ((borelApproximation (ComplexPoint F.over) N).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j : Type)) kk
              ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) (ComplexPoint F.over) kk N hNk).symm oc)) :=
        (unitTorusBorelComparison_existsUnique (ComplexPoint F.over)).choose_spec.1 kk oc N hNk
      have htarget : ordinaryCohomologyPullback ℂ (torusBorelRoofTarget (MonoidHom.pi fun _ : Unit =>
                (zpowGroupHom (c₁ - k * c₂)).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
              (ContinuousMap.id (ComplexPoint F.over)) (fun t y => by change (t ()) • y = ((t ()) ^ (c₁ - k * c₂)) • y; rw [htriv, htriv]) N).hom
            (((unitTorusBorelComparison_existsUnique (ComplexPoint F.over)).choose
              (DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint F.over) q : Type)) kk oc)).val N) =
          ordinaryCohomologyPullback ℂ (torusBorelRoofSource (MonoidHom.pi fun _ : Unit =>
                (zpowGroupHom (c₁ - k * c₂)).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
              (ComplexPoint F.over) N).hom
            (((unitTorusBorelComparison_existsUnique (ComplexPoint F.over)).choose
              (DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint F.over) q : Type)) kk oc)).val N) := by
        rw [hwN, hof, ← ordinaryCohomologyPullback_comp_stage,
          ← ordinaryCohomologyPullback_comp_stage, Category.assoc, hmapeq,
          ordinaryCohomologyPullback_comp_stage, ordinaryCohomologyPullback_comp_stage,
          ← hof, ← hwN]
      refine ordinaryCohomologyPullback_inj_of_isNConnected
        (torusBorelRoofSource (MonoidHom.pi fun _ : Unit =>
            (zpowGroupHom (c₁ - k * c₂)).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
          (ComplexPoint F.over) N).hom N
        (torusBorelRoofSource_isNConnected _
          (continuous_pi fun _ : Unit => (continuous_apply ()).zpow _) N) _ _ ?_ ?_ ?_
      · intro r hr
        have hrk : r ≠ kk := by omega
        exact ((torusBorelDegree_mem_iff Unit (ComplexPoint F.over)).mp hpurePB) N r (by exact_mod_cast hrk)
      · intro r hr
        have hrk : r ≠ kk := by omega
        exact ((torusBorelDegree_mem_iff Unit (ComplexPoint F.over)).mp hpure) N r (by exact_mod_cast hrk)
      · rw [← htarget]
        exact hspec
    refine DirectSum.ext fun r => ?_
    by_cases hr : r = kk
    · rw [hr]
      have ca := congrArg (fun c => c kk)
        (torusBorelCohomology_pullback_inclusion
          (torusBorelPullback (MonoidHom.pi fun _ : Unit =>
              (zpowGroupHom (c₁ - k * c₂)).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
            (continuous_pi fun _ : Unit => (continuous_apply ()).zpow _)
            (ContinuousMap.id (ComplexPoint F.over)) (fun t y => by change (t ()) • y = ((t ()) ^ (c₁ - k * c₂)) • y; rw [htriv, htriv])
            ((unitTorusBorelComparison_existsUnique (ComplexPoint F.over)).choose
              (DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint F.over) q : Type)) kk oc))) hnN)
      rw [Stack.ordinaryCohomologyPullback_apply] at ca
      have cb := congrArg (fun c => c kk)
        (torusBorelCohomology_pullback_inclusion
          ((unitTorusBorelComparison_existsUnique (ComplexPoint F.over)).choose
            (DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint F.over) q : Type)) kk oc)) hnN)
      rw [Stack.ordinaryCohomologyPullback_apply] at cb
      refine ca.symm.trans ?_
      rw [hstageN]
      exact cb
    · have h1 := ((torusBorelDegree_mem_iff Unit (ComplexPoint F.over)).mp hpurePB) n r (by exact_mod_cast hr)
      have h2 := ((torusBorelDegree_mem_iff Unit (ComplexPoint F.over)).mp hpure) n r (by exact_mod_cast hr)
      rw [h1, h2]
  | add x y hx hy =>
    haveI : AddHomClass (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ →ₐ[ℂ]
        BorelCohomologyRing (ComplexPoint F.over) ℂ) _ _ := AddMonoidHomClass.toAddHomClass
    haveI : AddHomClass (torusBorelCohomology Unit (ComplexPoint F.over) →ₐ[ℂ]
        torusBorelCohomology Unit (ComplexPoint F.over)) _ _ := AddMonoidHomClass.toAddHomClass
    haveI : AddHomClass (BorelCohomologyRing (ComplexPoint F.over) ℂ ≃ₐ[ℂ]
        torusBorelCohomology Unit (ComplexPoint F.over)) _ _ := AddMonoidHomClass.toAddHomClass
    rw [map_add, map_add, map_add, hx, hy]

/-- Substituting the scaled parameter in the trivial-action polynomial presentation is the
unit-torus pullback along the scaled character. -/
theorem borelTrivialActionPolynomialEquiv_comp_zpow (F : SmoothProjectiveComplexVariety)
    [MulAction ℂˣ (ComplexPoint F.over)] [ContinuousSMul ℂˣ (ComplexPoint F.over)]
    (htriv : ∀ (t : ℂˣ) (x : ComplexPoint F.over), t • x = x) (k c₁ c₂ : ℤ)
    (p : Polynomial (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)) :
    letI := unitTorusAction (ComplexPoint F.over)
    letI : ContinuousSMul (Unit → ℂˣ) (ComplexPoint F.over) :=
      ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
    borelTrivialActionPolynomialEquiv (ComplexPoint F.over) htriv
        (p.comp (Polynomial.C (algebraMap ℂ _ (((c₁ - k * c₂ : ℤ)) : ℂ)) * Polynomial.X)) =
      (unitTorusBorelComparison_existsUnique (ComplexPoint F.over)).choose.symm
        (torusBorelPullback
          (MonoidHom.pi fun _ : Unit =>
            (zpowGroupHom (c₁ - k * c₂)).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
          (continuous_pi fun _ : Unit => (continuous_apply ()).zpow _)
          (ContinuousMap.id (ComplexPoint F.over)) (fun t y => by change (t ()) • y = ((t ()) ^ (c₁ - k * c₂)) • y; rw [htriv, htriv])
          ((unitTorusBorelComparison_existsUnique (ComplexPoint F.over)).choose
            (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) htriv p))) := by
  letI := unitTorusAction (ComplexPoint F.over)
  letI : ContinuousSMul (Unit → ℂˣ) (ComplexPoint F.over) :=
    ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
  have Hcong : ∀ {I K Y Z : Type} [Finite I] [Finite K]
      [TopologicalSpace Y] [MulAction (I → ℂˣ) Y] [ContinuousSMul (I → ℂˣ) Y]
      [TopologicalSpace Z] [MulAction (K → ℂˣ) Z] [ContinuousSMul (K → ℂˣ) Z]
      {φ ψ : (I → ℂˣ) →* (K → ℂˣ)} (h : φ = ψ) (hφ : Continuous φ) (hψ : Continuous ψ)
      (f : C(Y, Z)) (hf1 : ∀ t y, f (t • y) = φ t • f y)
      (hf2 : ∀ t y, f (t • y) = ψ t • f y),
      @torusBorelPullback I K Y Z _ _ _ _ _ _ _ _ φ hφ f hf1 =
        @torusBorelPullback I K Y Z _ _ _ _ _ _ _ _ ψ hψ f hf2 := by
    intro I K _ _ Y Z _ _ _ _ _ _ φ ψ h _ _ _ _ _
    subst h
    rfl
  have HcharCong : ∀ {I Y : Type} [Finite I] [TopologicalSpace Y] [MulAction (I → ℂˣ) Y]
      [ContinuousSMul (I → ℂˣ) Y] {χ θ : (I → ℂˣ) →* ℂˣ} (hχ : Continuous χ)
      (hθ : Continuous θ), χ = θ →
      torusBorelCharacterClass I Y χ hχ = torusBorelCharacterClass I Y θ hθ := by
    intro I Y _ _ _ _ χ θ _ _ e
    cases e
    rfl
  have HcongMap : ∀ {I K Y Z : Type} [Finite I] [Finite K]
      [TopologicalSpace Y] [MulAction (I → ℂˣ) Y] [ContinuousSMul (I → ℂˣ) Y]
      [TopologicalSpace Z] [MulAction (K → ℂˣ) Z] [ContinuousSMul (K → ℂˣ) Z]
      {f g : C(Y, Z)} (h : f = g) (φ : (I → ℂˣ) →* (K → ℂˣ)) (hφ : Continuous φ)
      (hf1 : ∀ t y, f (t • y) = φ t • f y) (hf2 : ∀ t y, g (t • y) = φ t • g y),
      @torusBorelPullback I K Y Z _ _ _ _ _ _ _ _ φ hφ f hf1 =
        @torusBorelPullback I K Y Z _ _ _ _ _ _ _ _ φ hφ g hf2 := by
    intro I K _ _ Y Z _ _ _ _ _ _ f g h _ _ _ _
    subst h
    rfl
  have hlam : (unitTorusBorelComparison_existsUnique (ComplexPoint F.over)).choose
        (borelLambda (ComplexPoint F.over) ℂ) =
      torusBorelCharacterClass Unit (ComplexPoint F.over)
        (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()) (continuous_apply ()) := by
    have h := unitTorusBorelComparison_borelLambda (ComplexPoint F.over)
    rw [← h]
    exact AlgEquiv.apply_symm_apply _ _
  have hPBcc : torusBorelPullback (MonoidHom.pi fun _ : Unit =>
          (zpowGroupHom (c₁ - k * c₂)).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
        (continuous_pi fun _ : Unit => (continuous_apply ()).zpow _)
        (ContinuousMap.id (ComplexPoint F.over)) (fun t y => by change (t ()) • y = ((t ()) ^ (c₁ - k * c₂)) • y; rw [htriv, htriv])
        (torusBorelCharacterClass Unit (ComplexPoint F.over)
          (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()) (continuous_apply ())) =
      ((c₁ - k * c₂ : ℂ)) • torusBorelCharacterClass Unit (ComplexPoint F.over)
        (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()) (continuous_apply ()) := by
    have step1 : torusBorelPullback (MonoidHom.pi fun _ : Unit =>
          (zpowGroupHom (c₁ - k * c₂)).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
        (continuous_pi fun _ : Unit => (continuous_apply ()).zpow _)
        (ContinuousMap.id (ComplexPoint F.over)) (fun t y => by change (t ()) • y = ((t ()) ^ (c₁ - k * c₂)) • y; rw [htriv, htriv])
        (torusBorelCharacterClass Unit (ComplexPoint F.over)
          (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()) (continuous_apply ())) =
      torusBorelCharacterClass Unit (ComplexPoint F.over)
        ((Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()).comp
          (MonoidHom.pi fun _ : Unit =>
            (zpowGroupHom (c₁ - k * c₂)).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ())))
        (by continuity) :=
      torusBorelPullback_characterClass _ _ _ _ _ _
    rw [step1]
    have hχ : (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()).comp
          (MonoidHom.pi fun _ : Unit =>
            (zpowGroupHom (c₁ - k * c₂)).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ())) =
        (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()) ^ (c₁ - k * c₂) := by
      ext t
      simp [MonoidHom.zpow_apply, zpowGroupHom_apply]
    rw [HcharCong _ ((continuous_apply ()).zpow _) hχ,
      torusBorelCharacterClass_zpow (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()) (continuous_apply ())
        (c₁ - k * c₂) ((continuous_apply ()).zpow _)]
    push_cast <;> rfl
  have hC : ∀ a : OrdinaryCohomologyRing (ComplexPoint F.over) ℂ,
      torusBorelPullback (MonoidHom.pi fun _ : Unit =>
          (zpowGroupHom (c₁ - k * c₂)).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
        (continuous_pi fun _ : Unit => (continuous_apply ()).zpow _)
        (ContinuousMap.id (ComplexPoint F.over)) (fun t y => by change (t ()) • y = ((t ()) ^ (c₁ - k * c₂)) • y; rw [htriv, htriv])
        ((unitTorusBorelComparison_existsUnique (ComplexPoint F.over)).choose
          (ordinaryToBorelCohomology (ComplexPoint F.over) htriv a)) =
      (unitTorusBorelComparison_existsUnique (ComplexPoint F.over)).choose
        (ordinaryToBorelCohomology (ComplexPoint F.over) htriv a) :=
    fun a => torusBorelPullback_zpow_ordinaryToBorel F htriv k c₁ c₂ a
  haveI : AddHomClass (torusBorelCohomology Unit (ComplexPoint F.over) →ₐ[ℂ]
      torusBorelCohomology Unit (ComplexPoint F.over)) _ _ := AddMonoidHomClass.toAddHomClass
  haveI : AddHomClass (BorelCohomologyRing (ComplexPoint F.over) ℂ ≃ₐ[ℂ]
      torusBorelCohomology Unit (ComplexPoint F.over)) _ _ := AddMonoidHomClass.toAddHomClass
  haveI : AddHomClass (torusBorelCohomology Unit (ComplexPoint F.over) ≃ₐ[ℂ]
      BorelCohomologyRing (ComplexPoint F.over) ℂ) _ _ := AddMonoidHomClass.toAddHomClass
  haveI : AddHomClass (Polynomial (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) ≃+*
      BorelCohomologyRing (ComplexPoint F.over) ℂ) _ _ := AddMonoidHomClass.toAddHomClass
  induction p using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.C_comp, (borelTrivialActionPolynomialEquiv_spec _ _).1, hC a]
    exact (AlgEquiv.symm_apply_apply _ _).symm
  | add p q hp hq =>
    haveI : AddHomClass (torusBorelCohomology Unit (ComplexPoint F.over) →ₐ[ℂ]
        torusBorelCohomology Unit (ComplexPoint F.over)) _ _ := AddMonoidHomClass.toAddHomClass
    haveI : AddHomClass (BorelCohomologyRing (ComplexPoint F.over) ℂ ≃ₐ[ℂ]
        torusBorelCohomology Unit (ComplexPoint F.over)) _ _ := AddMonoidHomClass.toAddHomClass
    haveI : AddHomClass (Polynomial (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) ≃+*
        BorelCohomologyRing (ComplexPoint F.over) ℂ) _ _ := AddMonoidHomClass.toAddHomClass
    calc borelTrivialActionPolynomialEquiv (ComplexPoint F.over) htriv
          ((p + q).comp (Polynomial.C (algebraMap ℂ _ (((c₁ - k * c₂ : ℤ)) : ℂ)) * Polynomial.X))
        = borelTrivialActionPolynomialEquiv (ComplexPoint F.over) htriv
            (p.comp (Polynomial.C (algebraMap ℂ _ (((c₁ - k * c₂ : ℤ)) : ℂ)) * Polynomial.X)) +
          borelTrivialActionPolynomialEquiv (ComplexPoint F.over) htriv
            (q.comp (Polynomial.C (algebraMap ℂ _ (((c₁ - k * c₂ : ℤ)) : ℂ)) * Polynomial.X)) := by
          rw [Polynomial.add_comp, map_add]
      _ = (unitTorusBorelComparison_existsUnique (ComplexPoint F.over)).choose.symm
            (torusBorelPullback (MonoidHom.pi fun _ : Unit =>
                (zpowGroupHom (c₁ - k * c₂)).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
              (continuous_pi fun _ : Unit => (continuous_apply ()).zpow _)
              (ContinuousMap.id (ComplexPoint F.over)) (fun t y => by change (t ()) • y = ((t ()) ^ (c₁ - k * c₂)) • y; rw [htriv, htriv])
              ((unitTorusBorelComparison_existsUnique (ComplexPoint F.over)).choose
                (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) htriv p))) +
          (unitTorusBorelComparison_existsUnique (ComplexPoint F.over)).choose.symm
            (torusBorelPullback (MonoidHom.pi fun _ : Unit =>
                (zpowGroupHom (c₁ - k * c₂)).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
              (continuous_pi fun _ : Unit => (continuous_apply ()).zpow _)
              (ContinuousMap.id (ComplexPoint F.over)) (fun t y => by change (t ()) • y = ((t ()) ^ (c₁ - k * c₂)) • y; rw [htriv, htriv])
              ((unitTorusBorelComparison_existsUnique (ComplexPoint F.over)).choose
                (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) htriv q))) := by
          rw [hp, hq]
      _ = (unitTorusBorelComparison_existsUnique (ComplexPoint F.over)).choose.symm
            (torusBorelPullback (MonoidHom.pi fun _ : Unit =>
                (zpowGroupHom (c₁ - k * c₂)).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
              (continuous_pi fun _ : Unit => (continuous_apply ()).zpow _)
              (ContinuousMap.id (ComplexPoint F.over)) (fun t y => by change (t ()) • y = ((t ()) ^ (c₁ - k * c₂)) • y; rw [htriv, htriv])
              ((unitTorusBorelComparison_existsUnique (ComplexPoint F.over)).choose
                (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) htriv (p + q)))) := by
          rw [← map_add, ← map_add, ← map_add,
            map_add (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) htriv) p q]
  | monomial n a ih =>
    have hsucc : (Polynomial.C a) * Polynomial.X ^ (n + 1) =
        ((Polynomial.C a) * Polynomial.X ^ n) * Polynomial.X := by
      rw [pow_succ, ← mul_assoc]
    rw [hsucc]
    calc borelTrivialActionPolynomialEquiv (ComplexPoint F.over) htriv
              (((Polynomial.C a * Polynomial.X ^ n) * Polynomial.X).comp
                (Polynomial.C (algebraMap ℂ _ (((c₁ - k * c₂ : ℤ)) : ℂ)) * Polynomial.X)) =
            borelTrivialActionPolynomialEquiv (ComplexPoint F.over) htriv
                ((Polynomial.C a * Polynomial.X ^ n).comp
                  (Polynomial.C (algebraMap ℂ _ (((c₁ - k * c₂ : ℤ)) : ℂ)) * Polynomial.X)) *
              (algebraMap ℂ (BorelCohomologyRing (ComplexPoint F.over) ℂ) (((c₁ - k * c₂ : ℤ)) : ℂ) *
                borelLambda (ComplexPoint F.over) ℂ) := by
                have heq : (((Polynomial.C a * Polynomial.X ^ n) * Polynomial.X).comp
                      (Polynomial.C (algebraMap ℂ (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)
                        (((c₁ - k * c₂ : ℤ)) : ℂ)) * Polynomial.X)) =
                    ((Polynomial.C a * Polynomial.X ^ n).comp
                      (Polynomial.C (algebraMap ℂ (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)
                        (((c₁ - k * c₂ : ℤ)) : ℂ)) * Polynomial.X)) *
                    (Polynomial.X.comp
                      (Polynomial.C (algebraMap ℂ (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)
                        (((c₁ - k * c₂ : ℤ)) : ℂ)) * Polynomial.X)) :=
                  Polynomial.eval₂_mul_noncomm _ _ (fun k => by
                    rw [Polynomial.coeff_X]
                    split
                    · rw [map_one]; exact Commute.one_left _
                    · rw [map_zero]; exact Commute.zero_left _)
                rw [heq, Polynomial.X_comp, map_mul, map_mul,
                  (borelTrivialActionPolynomialEquiv_spec (ComplexPoint F.over) htriv).1, AlgHom.commutes,
                  (borelTrivialActionPolynomialEquiv_spec (ComplexPoint F.over) htriv).2] <;> push_cast <;> rfl
        _ = (unitTorusBorelComparison_existsUnique (ComplexPoint F.over)).choose.symm
              (torusBorelPullback (MonoidHom.pi fun _ : Unit =>
                  (zpowGroupHom (c₁ - k * c₂)).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
                (continuous_pi fun _ : Unit => (continuous_apply ()).zpow _)
                (ContinuousMap.id (ComplexPoint F.over)) (fun t y => by change (t ()) • y = ((t ()) ^ (c₁ - k * c₂)) • y; rw [htriv, htriv])
                ((unitTorusBorelComparison_existsUnique (ComplexPoint F.over)).choose
                  (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) htriv
                    ((Polynomial.C a * Polynomial.X ^ n) * Polynomial.X)))) := by
          rw [map_mul, map_mul, map_mul, map_mul, ← ih,
            (borelTrivialActionPolynomialEquiv_spec (ComplexPoint F.over) htriv).2, hlam, hPBcc,
            Algebra.smul_def, map_mul, AlgEquiv.commutes,
            unitTorusBorelComparison_borelLambda]
          push_cast
          rfl

/-- The class pushed forward from the fibre over infinity restricts, along a fixed component in that
fibre and for a one-parameter subgroup, to the restriction of the class of the fibre times the
weight of the tangent line of the projective line. -/
@[blueprint "HodgeAtoms.seidelGysinInfinity_restrict_fixed"]
theorem seidelGysinInfinity_restrict_fixed (k : ℤ) (j : Fin 3) (c₁ c₂ : ℤ)
    (F : SmoothProjectiveComplexVariety) (e : F.over ≅ Fc[g, j].1) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let E := seidelVarietyOf k W[X, I] (masterTarget_action_coordinates g)
    letI := E.pointsAction
    letI := E.pointsAction_continuousSMul
    letI : MulAction ℂˣ (ComplexPoint F.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint F.over)
    letI := loopCocharacterAction c₁ c₂ (ComplexPoint E.variety.over)
    letI := loopCocharacterAction_continuousSMul c₁ c₂ (ComplexPoint E.variety.over)
    ∀ (i : F.over ⟶ E.variety.over),
      (∀ x : ComplexPoint F.over, Point.map i x =
        E.points (seidelFibreInfinity k F[X, I] (x ≫ e.hom ≫ Fc[g, j].2))) →
    ∀ (hi : ∀ (t : ℂˣ) (x : ComplexPoint F.over),
        Point.continuousMap i (t • x) = t • Point.continuousMap i x)
      (hw : letI := masterTargetMulAction g
        ∀ (t : ℂˣ) (x : ComplexPoint F.over),
        Point.continuousMap (Y := (W[X, I]).over) (e.hom ≫ Fc[g, j].2) (t • x) =
          t • Point.continuousMap (Y := (W[X, I]).over) (e.hom ≫ Fc[g, j].2) x)
      (a : BorelCohomologyRing F[X, I] ℂ),
    let Q := (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) (fun _ _ => rfl)).symm
    Q (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap i) hi
        (torusBorelOneParameterRestriction c₁ c₂ (ComplexPoint E.variety.over)
          (E.classes (seidelGysinInfinity k F[X, I]
            (seidelTransport k F[X, I] (seidelFibrePullback 0 F[X, I] a)))))) =
      Polynomial.C (algebraMap ℂ _ ((-c₂ : ℤ) : ℂ)) * Polynomial.X *
        (Q (borelCohomologyRingPullback (R := ℂ)
          (Point.continuousMap (Y := (W[X, I]).over) (e.hom ≫ Fc[g, j].2)) hw a)).comp
          (Polynomial.C (algebraMap ℂ _ (((c₁ - k * c₂) : ℤ) : ℂ)) * Polynomial.X) := by
  have compat : ∀ {Y Z : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
      [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]
      (f : C(Y, Z)) (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y) (x : BorelCohomologyRing Z ℂ),
      letI := unitTorusAction Y
      letI : ContinuousSMul (Unit → ℂˣ) Y :=
        ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
      letI := unitTorusAction Z
      letI : ContinuousSMul (Unit → ℂˣ) Z :=
        ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
      (unitTorusBorelComparison_existsUnique Y).choose
          (borelCohomologyRingPullback (R := ℂ) f hf x) =
        torusBorelPullback (MonoidHom.pi fun _ : Unit => Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ())
          (continuous_pi fun _ : Unit => continuous_apply ()) f (fun t y => hf (t ()) y)
          ((unitTorusBorelComparison_existsUnique Z).choose x) :=
    fun f hf x => unitTorusBorelComparison_borelCohomologyRingPullback f hf x
  have Hcong : ∀ {I K Y Z : Type} [Finite I] [Finite K]
      [TopologicalSpace Y] [MulAction (I → ℂˣ) Y] [ContinuousSMul (I → ℂˣ) Y]
      [TopologicalSpace Z] [MulAction (K → ℂˣ) Z] [ContinuousSMul (K → ℂˣ) Z]
      {φ ψ : (I → ℂˣ) →* (K → ℂˣ)} (h : φ = ψ) (hφ : Continuous φ) (hψ : Continuous ψ)
      (f : C(Y, Z)) (hf1 : ∀ t y, f (t • y) = φ t • f y)
      (hf2 : ∀ t y, f (t • y) = ψ t • f y),
      @torusBorelPullback I K Y Z _ _ _ _ _ _ _ _ φ hφ f hf1 =
        @torusBorelPullback I K Y Z _ _ _ _ _ _ _ _ ψ hψ f hf2 := by
    intro I K _ _ Y Z _ _ _ _ _ _ φ ψ h _ _ _ _ _
    subst h
    rfl
  have HcharCong : ∀ {I Y : Type} [Finite I] [TopologicalSpace Y] [MulAction (I → ℂˣ) Y]
      [ContinuousSMul (I → ℂˣ) Y] {χ θ : (I → ℂˣ) →* ℂˣ} (hχ : Continuous χ)
      (hθ : Continuous θ), χ = θ →
      torusBorelCharacterClass I Y χ hχ = torusBorelCharacterClass I Y θ hθ := by
    intro I Y _ _ _ _ χ θ _ _ e
    cases e
    rfl
  have HcongMap : ∀ {I K Y Z : Type} [Finite I] [Finite K]
      [TopologicalSpace Y] [MulAction (I → ℂˣ) Y] [ContinuousSMul (I → ℂˣ) Y]
      [TopologicalSpace Z] [MulAction (K → ℂˣ) Z] [ContinuousSMul (K → ℂˣ) Z]
      {f g : C(Y, Z)} (h : f = g) (φ : (I → ℂˣ) →* (K → ℂˣ)) (hφ : Continuous φ)
      (hf1 : ∀ t y, f (t • y) = φ t • f y) (hf2 : ∀ t y, g (t • y) = φ t • g y),
      @torusBorelPullback I K Y Z _ _ _ _ _ _ _ _ φ hφ f hf1 =
        @torusBorelPullback I K Y Z _ _ _ _ _ _ _ _ φ hφ g hf2 := by
    intro I K _ _ Y Z _ _ _ _ _ _ f g h _ _ _ _
    subst h
    rfl
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  intro E
  letI := E.pointsAction
  letI := E.pointsAction_continuousSMul
  letI : MulAction ℂˣ (ComplexPoint F.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint F.over)
  letI := loopCocharacterAction c₁ c₂ (ComplexPoint E.variety.over)
  letI := loopCocharacterAction_continuousSMul c₁ c₂ (ComplexPoint E.variety.over)
  intro i hpt hi hw a
  have hcontLoop : Continuous ⇑((loopCocharacter c₁ c₂).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ())) :=
    (loopCocharacter_continuous c₁ c₂).comp (continuous_apply ())
  set gm : C(ComplexPoint F.over, F[X, I]) :=
    Point.continuousMap (Y := (W[X, I]).over) (e.hom ≫ Fc[g, j].2) with hgm
  set imap : C(ComplexPoint F.over, ComplexPoint E.variety.over) :=
    Point.continuousMap i with himap
  set zS : torusBorelCohomology Bool (SeidelSpace k F[X, I]) :=
    seidelGysinInfinity k F[X, I]
      (seidelTransport k F[X, I] (seidelFibrePullback 0 F[X, I] a)) with hzS
  letI := unitTorusAction (ComplexPoint F.over)
  letI := unitTorusAction F[X, I]
  letI := unitTorusAction (ComplexPoint E.variety.over)
  letI : ContinuousSMul (Unit → ℂˣ) (ComplexPoint F.over) :=
    ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
  letI : ContinuousSMul (Unit → ℂˣ) F[X, I] :=
    ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
  letI : ContinuousSMul (Unit → ℂˣ) (ComplexPoint E.variety.over) :=
    ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
  have hSd : ∀ p : Polynomial (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ),
      borelTrivialActionPolynomialEquiv (ComplexPoint F.over) (fun _ _ => rfl)
          (p.comp (Polynomial.C (algebraMap ℂ _ (((c₁ - k * c₂ : ℤ)) : ℂ)) * Polynomial.X)) =
        (unitTorusBorelComparison_existsUnique (ComplexPoint F.over)).choose.symm
          (torusBorelPullback
            (MonoidHom.pi fun _ : Unit =>
              (zpowGroupHom (c₁ - k * c₂)).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
            (continuous_pi fun _ : Unit => (continuous_apply ()).zpow _)
            (ContinuousMap.id (ComplexPoint F.over)) (fun t y => rfl)
            ((unitTorusBorelComparison_existsUnique (ComplexPoint F.over)).choose
              (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) (fun _ _ => rfl) p))) :=
    fun p => borelTrivialActionPolynomialEquiv_comp_zpow F (fun _ _ => rfl) k c₁ c₂ p
  have hfix : ∀ (c : ℂˣ) (x : ComplexPoint F.over), c • gm x = gm x := by
    intro c x
    exact (hw c x).symm
  have hmap : ((⟨E.points.symm, E.points.symm.continuous⟩ :
        C(ComplexPoint E.variety.over, SeidelSpace k F[X, I])).comp imap) =
      (seidelFibreInfinity k F[X, I]).comp gm := by
    ext x
    have h1 : E.points.symm (imap x) =
        seidelFibreInfinity k F[X, I] (x ≫ e.hom ≫ Fc[g, j].2) := by
      show E.points.symm (Point.map i x) = _
      rw [hpt x, E.points.symm_apply_apply]
    have h2 : gm x = x ≫ e.hom ≫ Fc[g, j].2 :=
      (Category.assoc x e.hom Fc[g, j].2).symm
    show E.points.symm (imap x) = seidelFibreInfinity k F[X, I] (gm x)
    rw [h1]
    congr 1
  have hmapx : ∀ x : ComplexPoint F.over,
      E.points.symm (imap x) = seidelFibreInfinity k F[X, I] (gm x) :=
    fun x => DFunLike.congr_fun hmap x
  have hclasses : ∀ x, E.classes x =
      @torusBorelPullback Bool Bool _ _ _ E.pointsAction _ _ _ _
        E.pointsAction_continuousSMul (seidelSpaceAction_continuousSMul k F[X, I])
        (MonoidHom.id _) continuous_id
        ⟨E.points.symm, E.points.symm.continuous⟩
        (fun t x => E.points.symm_apply_apply (t • E.points.symm x)) x := by
    intro x
    exact E.classes_apply x
  have hrestrInf : ∀ x, seidelRestrictInfinity k F[X, I] x =
      @torusBorelPullback Bool Bool _ _ _ (seidelFibreAction k F[X, I]) _ _ _ _
        (seidelFibreAction_continuousSMul k F[X, I]) (seidelSpaceAction_continuousSMul k F[X, I])
        (MonoidHom.id _) continuous_id
        (seidelFibreInfinity k F[X, I]) (seidelFibreInfinity_equivariant k F[X, I]) x := by
    intro x
    exact DFunLike.congr_fun (seidelRestrictInfinity_eq (k := k) (Y := F[X, I])) x
  have hshear : ∀ s : ℂˣ, seidelTorusShear k (loopCocharacter c₁ c₂ s) =
      loopCocharacter (c₁ - k * c₂) c₂ s := by
    intro s
    funext i
    cases i
    · rfl
    · change seidelFibreCharacter k (loopCocharacter c₁ c₂ s) = s ^ (c₁ - k * c₂)
      rw [seidelFibreCharacter_apply]
      change (s ^ c₁) * (s ^ c₂) ^ (-k) = s ^ (c₁ - k * c₂)
      rw [← zpow_mul, ← zpow_add]
      congr 1
      ring
  have htransport : ∀ x, seidelTransport k F[X, I] x =
      @torusBorelPullback Bool Bool _ _ _ (seidelFibreAction k F[X, I]) _
        (seidelFibreAction 0 F[X, I]) _ _
        (seidelFibreAction_continuousSMul k F[X, I])
        (seidelFibreAction_continuousSMul 0 F[X, I])
        (seidelTorusShear k) (seidelTorusShear_continuous k)
        (ContinuousMap.id F[X, I]) (fun t y => by
          change seidelFibreCharacter k t • y =
            seidelFibreCharacter 0 (seidelTorusShear k t) • y
          rw [seidelFibreCharacter_zero_shear]) x := by
    intro x
    have h := DFunLike.congr_fun (seidelTransport_toAlgHom k F[X, I]) x
    rw [seidelTransportHom_def] at h
    exact h
  have hpull0 : seidelFibrePullback 0 F[X, I] a =
      @torusBorelPullback Bool Unit F[X, I] F[X, I] _ (seidelFibreAction 0 F[X, I]) _
        (unitTorusAction F[X, I]) _ _ (seidelFibreAction_continuousSMul 0 F[X, I])
        ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
        (MonoidHom.pi fun _ : Unit => seidelFibreCharacter 0)
        (continuous_pi fun _ : Unit => seidelFibreCharacter_continuous 0)
        (ContinuousMap.id F[X, I]) (fun t y => rfl)
        ((unitTorusBorelComparison_existsUnique F[X, I]).choose a) := by
    change (@borelToTorusPullback Bool F[X, I] F[X, I] _ _ (seidelFibreAction 0 F[X, I])
      (seidelFibreAction_continuousSMul 0 F[X, I]) _ (masterTargetMulAction g)
      (masterTarget_continuousSMul g) (seidelFibreCharacter 0)
      (seidelFibreCharacter_continuous 0) (ContinuousMap.id F[X, I])
      (fun t y => rfl)) a = _
    rw [@borelToTorusPullback_eq Bool F[X, I] _ _ (seidelFibreAction 0 F[X, I])
      (seidelFibreAction_continuousSMul 0 F[X, I]) F[X, I] _ (masterTargetMulAction g)
      (masterTarget_continuousSMul g) (seidelFibreCharacter 0)
      (seidelFibreCharacter_continuous 0) (ContinuousMap.id F[X, I]) (fun t y => rfl)]
    rfl
  have hUErestrict : (unitTorusBorelComparison_existsUnique (ComplexPoint E.variety.over)).choose
        (torusBorelOneParameterRestriction c₁ c₂ (ComplexPoint E.variety.over) (E.classes zS)) =
      torusBorelPullback ((loopCocharacter c₁ c₂).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
        hcontLoop
        (ContinuousMap.id (ComplexPoint E.variety.over)) (fun _ _ => rfl) (E.classes zS) := by
    have hrestrict := @torusBorelOneParameterRestriction_apply c₁ c₂
      (ComplexPoint E.variety.over) _ E.pointsAction E.pointsAction_continuousSMul (E.classes zS)
    rw [hrestrict]
    change (unitTorusBorelComparison_existsUnique (ComplexPoint E.variety.over)).choose
        ((unitTorusBorelComparison_existsUnique (ComplexPoint E.variety.over)).choose.symm
          (torusBorelPullback ((loopCocharacter c₁ c₂).comp
              (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
            hcontLoop
            (ContinuousMap.id (ComplexPoint E.variety.over)) (fun _ _ => rfl) (E.classes zS))) = _
    exact AlgEquiv.apply_symm_apply _ _
  have hgmloopEquiv : ∀ (t : Unit → ℂˣ) (x : ComplexPoint F.over),
      gm (t • x) = @SMul.smul (Bool → ℂˣ) F[X, I] (seidelFibreAction k F[X, I]).toSMul
        (((loopCocharacter c₁ c₂).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ())) t) (gm x) := by
    intro t x
    show gm x = seidelFibreCharacter k (loopCocharacter c₁ c₂ (t ())) • gm x
    rw [hfix]
  have hfibreGm : ∀ (t : Unit → ℂˣ) (x : ComplexPoint F.over),
      seidelFibreInfinity k F[X, I] (gm (t • x)) =
        (((MonoidHom.id (Bool → ℂˣ)).comp ((loopCocharacter c₁ c₂).comp
          (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))) t) •
          seidelFibreInfinity k F[X, I] (gm x) := by
    intro t x
    rw [hgmloopEquiv t x]
    show seidelFibreInfinity k F[X, I]
      (seidelFibreCharacter k (loopCocharacter c₁ c₂ (t ())) • gm x) = _
    exact seidelFibreInfinity_equivariant k F[X, I] _ _
  letI := seidelSpaceAction_continuousSMul k F[X, I]
  have hcharPB : @torusBorelPullback Unit Bool (ComplexPoint F.over) F[X, I] _ _ _ (seidelFibreAction k F[X, I]) _ _ _ (seidelFibreAction_continuousSMul k F[X, I]) ((loopCocharacter c₁ c₂).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
        hcontLoop gm hgmloopEquiv
        (seidelFibreLoopParameter k F[X, I]) =
      ((c₂ : ℂ)) • torusBorelCharacterClass Unit (ComplexPoint F.over)
        (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()) (continuous_apply ()) := by
    have step1 : @torusBorelPullback Unit Bool (ComplexPoint F.over) F[X, I] _ _ _ (seidelFibreAction k F[X, I]) _ _ _ (seidelFibreAction_continuousSMul k F[X, I]) ((loopCocharacter c₁ c₂).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
          hcontLoop gm hgmloopEquiv
          (seidelFibreLoopParameter k F[X, I]) =
        torusBorelCharacterClass Unit (ComplexPoint F.over)
          ((Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false).comp
            ((loopCocharacter c₁ c₂).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ())))
          ((continuous_apply false).comp
            hcontLoop) := by
      rw [seidelFibreLoopParameter_def]
      exact @torusBorelPullback_characterClass Unit Bool (ComplexPoint F.over) F[X, I] _ _ _ _ _ _ (seidelFibreAction k F[X, I]) (seidelFibreAction_continuousSMul k F[X, I]) _ _ _ _ _ _
    have hχ : (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false).comp
          ((loopCocharacter c₁ c₂).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ())) =
        (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()) ^ c₂ := by
      ext t
      rfl
    calc @torusBorelPullback Unit Bool (ComplexPoint F.over) F[X, I] _ _ _ (seidelFibreAction k F[X, I]) _ _ _ (seidelFibreAction_continuousSMul k F[X, I]) ((loopCocharacter c₁ c₂).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
            hcontLoop gm hgmloopEquiv
            (seidelFibreLoopParameter k F[X, I])
        = torusBorelCharacterClass Unit (ComplexPoint F.over)
            ((Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false).comp
              ((loopCocharacter c₁ c₂).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ())))
            ((continuous_apply false).comp
              hcontLoop) := step1
      _ = torusBorelCharacterClass Unit (ComplexPoint F.over)
            ((Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()) ^ c₂)
            ((continuous_apply ()).zpow c₂) := HcharCong _ _ hχ
      _ = ((c₂ : ℂ)) • torusBorelCharacterClass Unit (ComplexPoint F.over)
            (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()) (continuous_apply ()) :=
          torusBorelCharacterClass_zpow _ _ _ _
  have hgmzpow : ∀ (t : Unit → ℂˣ) (x : ComplexPoint F.over),
      gm (t • x) = ((MonoidHom.pi fun _ : Unit =>
        (zpowGroupHom (c₁ - k * c₂)).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ())) t) • gm x := by
    intro t x
    show gm x = ((t ()) ^ (c₁ - k * c₂)) • gm x
    rw [hfix]
  have hfcomp1 : ∀ (t : Unit → ℂˣ) (x : ComplexPoint F.over),
      ((ContinuousMap.id F[X, I]).comp gm) (t • x) =
        @SMul.smul (Bool → ℂˣ) F[X, I] (seidelFibreAction 0 F[X, I]).toSMul
          (((seidelTorusShear k).comp ((loopCocharacter c₁ c₂).comp
            (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))) t)
          (((ContinuousMap.id F[X, I]).comp gm) x) := by
    intro t x
    calc ((ContinuousMap.id F[X, I]).comp gm) (t • x) = gm x := rfl
      _ = seidelFibreCharacter 0 (seidelTorusShear k (loopCocharacter c₁ c₂ (t ()))) • gm x :=
        (hfix _ x).symm
      _ = @SMul.smul (Bool → ℂˣ) F[X, I] (seidelFibreAction 0 F[X, I]).toSMul
          (((seidelTorusShear k).comp ((loopCocharacter c₁ c₂).comp
            (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))) t)
          (((ContinuousMap.id F[X, I]).comp gm) x) := rfl
  have hfcomp2 : ∀ (t : Unit → ℂˣ) (x : ComplexPoint F.over),
      ((ContinuousMap.id F[X, I]).comp ((ContinuousMap.id F[X, I]).comp gm)) (t • x) =
        (fun _ : Unit => seidelFibreCharacter 0 (seidelTorusShear k (loopCocharacter c₁ c₂ (t ())))) •
          (((ContinuousMap.id F[X, I]).comp ((ContinuousMap.id F[X, I]).comp gm)) x) := by
    intro t x
    calc ((ContinuousMap.id F[X, I]).comp ((ContinuousMap.id F[X, I]).comp gm)) (t • x) =
        gm x := rfl
      _ = seidelFibreCharacter 0 (seidelTorusShear k (loopCocharacter c₁ c₂ (t ()))) • gm x :=
        (hfix _ x).symm
      _ = _ := rfl
  have hchar0shear : ∀ (t : Unit → ℂˣ),
      seidelFibreCharacter 0 (seidelTorusShear k (loopCocharacter c₁ c₂ (t ()))) =
        (t ()) ^ (c₁ - k * c₂) := by
    intro t
    rw [hshear (t ()), seidelFibreCharacter_apply]
    change (t ()) ^ (c₁ - k * c₂) * ((t ()) ^ c₂) ^ (-(0 : ℤ)) = (t ()) ^ (c₁ - k * c₂)
    simp
  have hgmcomp2 : ∀ (t : Unit → ℂˣ) (x : ComplexPoint F.over),
      ((ContinuousMap.id F[X, I]).comp gm) (t • x) =
        (fun _ : Unit => seidelFibreCharacter 0 (seidelTorusShear k (loopCocharacter c₁ c₂ (t ())))) •
          (((ContinuousMap.id F[X, I]).comp gm) x) := by
    intro t x
    calc ((ContinuousMap.id F[X, I]).comp gm) (t • x) = gm x := rfl
      _ = ((t ()) ^ (c₁ - k * c₂)) • gm x := (hfix _ x).symm
      _ = seidelFibreCharacter 0 (seidelTorusShear k (loopCocharacter c₁ c₂ (t ()))) • gm x := by
        rw [hchar0shear t]
      _ = _ := rfl
  have hgmzpow2 : ∀ (t : Unit → ℂˣ) (x : ComplexPoint F.over),
      gm (t • x) =
        (fun _ : Unit => seidelFibreCharacter 0 (seidelTorusShear k (loopCocharacter c₁ c₂ (t ())))) • gm x := by
    intro t x
    calc gm (t • x) = gm x := rfl
      _ = ((t ()) ^ (c₁ - k * c₂)) • gm x := (hfix _ x).symm
      _ = seidelFibreCharacter 0 (seidelTorusShear k (loopCocharacter c₁ c₂ (t ()))) • gm x := by
        rw [hchar0shear t]
      _ = _ := rfl
  have hwPB : @torusBorelPullback Unit Bool (ComplexPoint F.over) F[X, I] _ _ _ (seidelFibreAction k F[X, I]) _ _ _ (seidelFibreAction_continuousSMul k F[X, I]) ((loopCocharacter c₁ c₂).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
        hcontLoop gm hgmloopEquiv
        (seidelTransport k F[X, I] (seidelFibrePullback 0 F[X, I] a)) =
      torusBorelPullback (MonoidHom.pi fun _ : Unit =>
          (zpowGroupHom (c₁ - k * c₂)).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
        (continuous_pi fun _ : Unit => (continuous_apply ()).zpow _) gm hgmzpow
        ((unitTorusBorelComparison_existsUnique F[X, I]).choose a) := by
    rw [htransport, hpull0, ← AlgHom.comp_apply, ← @torusBorelPullback_comp Unit Bool Bool (ComplexPoint F.over) F[X, I] F[X, I] _ _ _ _ _ _ _ (seidelFibreAction k F[X, I]) (seidelFibreAction_continuousSMul k F[X, I]) _ (seidelFibreAction 0 F[X, I]) (seidelFibreAction_continuousSMul 0 F[X, I]) _ _ _ _ _ _ _ _ _,
      ← AlgHom.comp_apply]
    erw [← @torusBorelPullback_comp Unit Bool Unit (ComplexPoint F.over) F[X, I] F[X, I] _ _ _ _ _ _ _ (seidelFibreAction 0 F[X, I]) (seidelFibreAction_continuousSMul 0 F[X, I]) _ (unitTorusAction F[X, I]) ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩ _ _ _ _ _ _ _ _ _,
      HcongMap (ContinuousMap.id_comp _), HcongMap (ContinuousMap.id_comp _), @Hcong Unit Unit (ComplexPoint F.over) F[X, I] _ _ _ _ _ _ _ _ ((MonoidHom.pi fun _ : Unit => seidelFibreCharacter 0).comp ((seidelTorusShear k).comp ((loopCocharacter c₁ c₂).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ())))) (MonoidHom.pi fun _ : Unit => (zpowGroupHom (c₁ - k * c₂)).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ())) (by
        refine MonoidHom.ext fun t => ?_
        funext i
        simp only [MonoidHom.comp_apply, MonoidHom.pi_apply, Pi.evalMonoidHom_apply,
          zpowGroupHom_apply]
        rw [hshear (t ()), seidelFibreCharacter_apply]
        change (t ()) ^ (c₁ - k * c₂) * ((t ()) ^ c₂) ^ (-(0 : ℤ)) = (t ()) ^ (c₁ - k * c₂)
        simp) _ _ _ _ _]
    · intro t x
      calc ((ContinuousMap.id F[X, I]).comp gm) (t • x) = gm x := rfl
        _ = seidelFibreCharacter 0 (seidelTorusShear k (loopCocharacter c₁ c₂ (t ()))) • gm x :=
          (hfix _ x).symm
        _ = _ := rfl
    · intro t x
      calc ((ContinuousMap.id F[X, I]).comp ((ContinuousMap.id F[X, I]).comp gm)) (t • x) =
          gm x := rfl
        _ = seidelFibreCharacter 0 (seidelTorusShear k (loopCocharacter c₁ c₂ (t ()))) • gm x :=
          (hfix _ x).symm
        _ = _ := rfl
    · intro t x
      calc ((ContinuousMap.id F[X, I]).comp gm) (t • x) = gm x := rfl
        _ = ((t ()) ^ (c₁ - k * c₂)) • gm x := (hfix _ x).symm
        _ = seidelFibreCharacter 0 (seidelTorusShear k (loopCocharacter c₁ c₂ (t ()))) • gm x := by
          rw [hchar0shear t]
        _ = _ := rfl
    · intro t x
      calc gm (t • x) = gm x := rfl
        _ = ((t ()) ^ (c₁ - k * c₂)) • gm x := (hfix _ x).symm
        _ = seidelFibreCharacter 0 (seidelTorusShear k (loopCocharacter c₁ c₂ (t ()))) • gm x := by
          rw [hchar0shear t]
        _ = _ := rfl
  haveI : AddHomClass (torusBorelCohomology Unit (ComplexPoint F.over) →ₐ[ℂ]
      torusBorelCohomology Unit (ComplexPoint F.over)) _ _ := AddMonoidHomClass.toAddHomClass
  haveI : AddHomClass (BorelCohomologyRing (ComplexPoint F.over) ℂ ≃ₐ[ℂ]
      torusBorelCohomology Unit (ComplexPoint F.over)) _ _ := AddMonoidHomClass.toAddHomClass
  haveI : AddMonoidHomClass (torusBorelCohomology Unit (ComplexPoint F.over) →ₐ[ℂ]
      torusBorelCohomology Unit (ComplexPoint F.over)) _ _ :=
    inferInstanceAs (AddMonoidHomClass (torusBorelCohomology Unit (ComplexPoint F.over) →ₐ[ℂ]
      torusBorelCohomology Unit (ComplexPoint F.over)) _ _)
  have hLHS : (unitTorusBorelComparison_existsUnique (ComplexPoint F.over)).choose
        (borelCohomologyRingPullback (R := ℂ) imap hi
          (torusBorelOneParameterRestriction c₁ c₂ (ComplexPoint E.variety.over) (E.classes zS))) =
      (algebraMap ℂ _ ((-c₂ : ℤ) : ℂ)) * torusBorelCharacterClass Unit (ComplexPoint F.over)
          (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()) (continuous_apply ()) *
        torusBorelPullback (MonoidHom.pi fun _ : Unit =>
            (zpowGroupHom (c₁ - k * c₂)).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
          (continuous_pi fun _ : Unit => (continuous_apply ()).zpow _) gm hgmzpow
          ((unitTorusBorelComparison_existsUnique F[X, I]).choose a) := by
    have hequiv : ∀ (t : Bool → ℂˣ) (y : F[X, I]),
        seidelFibreInfinity k F[X, I] (@SMul.smul (Bool → ℂˣ) F[X, I] (seidelFibreAction k F[X, I]).toSMul t y) =
          (MonoidHom.id (Bool → ℂˣ)) t • seidelFibreInfinity k F[X, I] y :=
      fun t y => seidelFibreInfinity_equivariant k F[X, I] t y
    have hcompF : ((@torusBorelPullback Unit Bool (ComplexPoint F.over) F[X, I] _ _ _ (seidelFibreAction k F[X, I]) _ _ _ (seidelFibreAction_continuousSMul k F[X, I]) ((loopCocharacter c₁ c₂).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
          hcontLoop gm hgmloopEquiv).comp
        (@torusBorelPullback Bool Bool _ _ _ (seidelFibreAction k F[X, I]) _ _ _ _
          (seidelFibreAction_continuousSMul k F[X, I]) (seidelSpaceAction_continuousSMul k F[X, I])
          (MonoidHom.id _) continuous_id (seidelFibreInfinity k F[X, I])
          (seidelFibreInfinity_equivariant k F[X, I]))) =
      torusBorelPullback ((MonoidHom.id (Bool → ℂˣ)).comp
          ((loopCocharacter c₁ c₂).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ())))
        (continuous_id.comp hcontLoop)
        ((seidelFibreInfinity k F[X, I]).comp gm) hfibreGm :=
      (@torusBorelPullback_comp Unit Bool Bool (ComplexPoint F.over) F[X, I] (SeidelSpace k F[X, I]) _ _ _ _ _ _ _ (seidelFibreAction k F[X, I]) (seidelFibreAction_continuousSMul k F[X, I]) _ _ _ _ _ _ _ _ hgmloopEquiv _ hequiv hfibreGm).symm
    rw [compat imap hi _, hUErestrict, ← AlgHom.comp_apply,
      ← torusBorelPullback_comp _ _ _ _ _ (fun t y => hi (t ()) y) _ (fun _ _ => rfl)
        (fun t y => hi (t ()) y)]
    erw [HcongMap (ContinuousMap.id_comp _)]
    rw [Hcong (by ext t i; rfl), hclasses, ← AlgHom.comp_apply]
    erw [← @torusBorelPullback_comp Unit Bool Bool (ComplexPoint F.over) (ComplexPoint E.variety.over) (SeidelSpace k F[X, I]) _ _ _ _ _ _ _ E.pointsAction E.pointsAction_continuousSMul _ _ _ _ _ _ _ _ _ _ _ (fun t x => by
        show E.points.symm (imap x) = (loopCocharacter c₁ c₂ (t ())) • E.points.symm (imap x)
        rw [hmapx x, ← seidelFibreInfinity_equivariant, hfix])]
    rw [HcongMap hmap, @Hcong Unit Bool (ComplexPoint F.over) (SeidelSpace k F[X, I]) _ _ _ _ _ _ _ _ ((MonoidHom.id (Bool → ℂˣ)).comp (((loopCocharacter c₁ c₂).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ())).comp (MonoidHom.pi fun _ : Unit => Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))) ((MonoidHom.id (Bool → ℂˣ)).comp ((loopCocharacter c₁ c₂).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))) (by refine MonoidHom.ext fun t => ?_; funext i; simp) _ _ _ _ _,
      ← hcompF,
      AlgHom.comp_apply, ← hrestrInf]
    · letI := seidelFibreAction k F[X, I]
      letI := seidelFibreAction_continuousSMul k F[X, I]
      rw [hzS]
      exact algHom_eq_neg_mul_of_add_eq_zero _ _ _ _ c₂ _ _
        (seidelGysinInfinity_restrictInfinity_add k F[X, I] _) hcharPB hwPB
    · exact continuous_id.comp hcontLoop
    · intro t x
      show seidelFibreInfinity k F[X, I] (gm x) =
        (loopCocharacter c₁ c₂ (t ())) • seidelFibreInfinity k F[X, I] (gm x)
      rw [← seidelFibreInfinity_equivariant, hfix]
    · intro t y
      show seidelFibreInfinity k F[X, I] (gm y) =
        (loopCocharacter c₁ c₂ (t ())) • seidelFibreInfinity k F[X, I] (gm y)
      rw [← seidelFibreInfinity_equivariant, hfix]
    · exact hcontLoop.comp (continuous_pi fun _ : Unit => continuous_apply ())
    all_goals
      first
        | exact continuous_id.comp hcontLoop
        | exact hcontLoop.comp (continuous_pi fun _ : Unit => continuous_apply ())
        | exact continuous_pi fun _ : Unit => continuous_apply ()
        | (intro t x; exact hi (t ()) x)
        | (intro t x; rfl)
  have hlam : (unitTorusBorelComparison_existsUnique (ComplexPoint F.over)).choose
        (borelLambda (ComplexPoint F.over) ℂ) =
      torusBorelCharacterClass Unit (ComplexPoint F.over)
        (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()) (continuous_apply ()) := by
    have h := unitTorusBorelComparison_borelLambda (ComplexPoint F.over)
    rw [← h]
    exact AlgEquiv.apply_symm_apply _ _
  haveI : AddHomClass (torusBorelCohomology Unit (ComplexPoint F.over) →ₐ[ℂ]
      torusBorelCohomology Unit (ComplexPoint F.over)) _ _ := AddMonoidHomClass.toAddHomClass
  haveI : AddHomClass (BorelCohomologyRing (ComplexPoint F.over) ℂ ≃ₐ[ℂ]
      torusBorelCohomology Unit (ComplexPoint F.over)) _ _ := AddMonoidHomClass.toAddHomClass
  haveI : AddHomClass (Polynomial (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) ≃+*
      BorelCohomologyRing (ComplexPoint F.over) ℂ) _ _ := AddMonoidHomClass.toAddHomClass
  have hRHS : (unitTorusBorelComparison_existsUnique (ComplexPoint F.over)).choose
        (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) (fun _ _ => rfl)
          (Polynomial.C (algebraMap ℂ _ ((-c₂ : ℤ) : ℂ)) * Polynomial.X *
            ((borelTrivialActionPolynomialEquiv (ComplexPoint F.over) (fun _ _ => rfl)).symm
              (borelCohomologyRingPullback (R := ℂ) gm hw a)).comp
            (Polynomial.C (algebraMap ℂ _ (((c₁ - k * c₂ : ℤ)) : ℂ)) * Polynomial.X))) =
      (algebraMap ℂ _ ((-c₂ : ℤ) : ℂ) *
        torusBorelCharacterClass Unit (ComplexPoint F.over)
          (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()) (continuous_apply ())) *
        torusBorelPullback (MonoidHom.pi fun _ : Unit =>
            (zpowGroupHom (c₁ - k * c₂)).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
          (continuous_pi fun _ : Unit => (continuous_apply ()).zpow _) gm hgmzpow
          ((unitTorusBorelComparison_existsUnique F[X, I]).choose a) := by
    have hfR2 : ∀ (t : Unit → ℂˣ) (x : ComplexPoint F.over),
        gm (t • x) =
          ((MonoidHom.pi fun _ : Unit => Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()) t) • gm x := by
      intro t x
      show gm x = (t ()) • gm x
      exact (hfix _ x).symm
    have hfR : ∀ (t : Unit → ℂˣ) (x : ComplexPoint F.over),
        gm ((ContinuousMap.id (ComplexPoint F.over)) (t • x)) =
          (((MonoidHom.pi fun _ : Unit => Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()).comp
            (MonoidHom.pi fun _ : Unit =>
              (zpowGroupHom (c₁ - k * c₂)).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))) t) •
            gm ((ContinuousMap.id (ComplexPoint F.over)) x) := by
      intro t x
      simp only [MonoidHom.comp_apply]
      show gm x = ((t ()) ^ (c₁ - k * c₂)) • gm x
      rw [hfix]
    have hfR' : ∀ (t : Unit → ℂˣ) (y : ComplexPoint F.over),
        gm (t • y) =
          (((MonoidHom.pi fun _ : Unit => Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()).comp
            (MonoidHom.pi fun _ : Unit =>
              (zpowGroupHom (c₁ - k * c₂)).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))) t) •
            gm y := by
      intro t y
      simp only [MonoidHom.comp_apply]
      show gm y = ((t ()) ^ (c₁ - k * c₂)) • gm y
      rw [hfix]
    rw [map_mul, map_mul, map_mul, (borelTrivialActionPolynomialEquiv_spec (ComplexPoint F.over) (fun _ _ => rfl)).1,
      (borelTrivialActionPolynomialEquiv_spec (ComplexPoint F.over) (fun _ _ => rfl)).2, AlgHom.commutes, hSd,
      RingEquiv.apply_symm_apply, compat gm hw a, ← AlgHom.comp_apply,
      ← @torusBorelPullback_comp Unit Unit Unit (ComplexPoint F.over) (ComplexPoint F.over) F[X, I]
          _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun t y => rfl) _ hfR2 hfR,
      HcongMap (ContinuousMap.comp_id _)
        ((MonoidHom.pi fun _ : Unit => Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()).comp
          (MonoidHom.pi fun _ : Unit =>
            (zpowGroupHom (c₁ - k * c₂)).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ())))
        ((continuous_pi fun _ : Unit => continuous_apply ()).comp
          (continuous_pi fun _ : Unit => (continuous_apply ()).zpow _)) hfR hfR',
      AlgEquiv.apply_symm_apply, @Hcong _ _ _ _ _ _ _ _ _ _ _ _ ((MonoidHom.pi fun x => Pi.evalMonoidHom (fun x => ℂˣ) ()).comp (MonoidHom.pi fun x => (zpowGroupHom (c₁ - k * c₂)).comp (Pi.evalMonoidHom (fun x => ℂˣ) ()))) (MonoidHom.pi fun x => (zpowGroupHom (c₁ - k * c₂)).comp (Pi.evalMonoidHom (fun x => ℂˣ) ())) (by ext t i; rfl) _ _ _ _ _, map_mul, AlgEquiv.commutes, hlam]
  have hgoal : borelCohomologyRingPullback (R := ℂ) imap hi
        (torusBorelOneParameterRestriction c₁ c₂ (ComplexPoint E.variety.over) (E.classes zS)) =
      borelTrivialActionPolynomialEquiv (ComplexPoint F.over) (fun _ _ => rfl)
        (Polynomial.C (algebraMap ℂ _ ((-c₂ : ℤ) : ℂ)) * Polynomial.X *
          ((borelTrivialActionPolynomialEquiv (ComplexPoint F.over) (fun _ _ => rfl)).symm
            (borelCohomologyRingPullback (R := ℂ) gm hw a)).comp
          (Polynomial.C (algebraMap ℂ _ (((c₁ - k * c₂ : ℤ)) : ℂ)) * Polynomial.X)) := by
    refine EquivLike.injective (unitTorusBorelComparison_existsUnique (ComplexPoint F.over)).choose ?_
    rw [hLHS, hRHS]
  show (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) (fun _ _ => rfl)).symm
      (borelCohomologyRingPullback (R := ℂ) imap hi
        (torusBorelOneParameterRestriction c₁ c₂ (ComplexPoint E.variety.over) (E.classes zS))) =
    Polynomial.C (algebraMap ℂ _ ((-c₂ : ℤ) : ℂ)) * Polynomial.X *
      ((borelTrivialActionPolynomialEquiv (ComplexPoint F.over) (fun _ _ => rfl)).symm
        (borelCohomologyRingPullback (R := ℂ) gm hw a)).comp
        (Polynomial.C (algebraMap ℂ _ (((c₁ - k * c₂ : ℤ)) : ℂ)) * Polynomial.X)
  rw [hgoal]
  exact RingEquiv.symm_apply_apply _ _

end HodgeAtoms
