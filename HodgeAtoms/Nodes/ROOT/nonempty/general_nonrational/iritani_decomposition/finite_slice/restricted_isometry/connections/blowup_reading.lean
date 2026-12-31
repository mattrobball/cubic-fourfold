module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_curve_monomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.laurent_coefficient_map_public.IsLaurentCoefficientMap
public import TauCeti.AlgebraicTopology.Singular.Additivity
public import TauCeti.Topology.Separation.Sigma
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.curve_monomial.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.base_clause
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.blowup_clause
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.center_clause
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.actual_novikov_to_bulk.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.substitution_euler_finsum_ite_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_curve_monomial.novikov_to_bulk_single.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.substitution_euler_curve_monomial_zfree_novikov_single

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry

namespace HodgeAtoms

open Nodes.«def».proper_numerical_curve_pushforward
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open BlowupCoefficientRings CurveEnergyAndConeFiltrations
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] admissibleParameterPullback
attribute [local irreducible] oneCycleGroup
attribute [local irreducible] equivariantCurveLattice laurentQuantumModules
attribute [local irreducible] novikovRing zBulkSeriesRing
attribute [local irreducible] blowupTargetCompletion blowupLaurent coneBulkCoefficient

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I

variable (X Z : SmoothProjectiveComplexVariety)
  (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ X.over.hom))
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
  (m : ℕ∞) = Order.coheight z ∧
  ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I)
  (ω : AmpleRealDivisorClass DeformationCenter[X.over,I].blowUp)
  (N : FiniteLocallyFreeSheaf.FixedRank Z.scheme r)
  (hN : Nonempty (N.1.obj ≅ SheafOfModules.dual
  (Scheme.Hom.conormal (eZ.hom.left ≫ I.subschemeι)).obj))
  (ℓX : ((oneCycleGroup X.over.left ⧸
  (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
    (Fin 3 → ℤ)) →+ ℝ)
  (hℓX : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) g).2.1.2.1, x ≠ 0 → 0 < ℓX x)
  (hiX : ℓX ∈ @interior _
  (TopologicalSpace.induced (fun f : _ →+ ℝ => (f : _ → ℝ)) inferInstance)
  {f | ∀ c : (equivariantCurveLattice ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g).2.1.2.1, 0 ≤ f c.val})
  (ℓXt : ((oneCycleGroup X.over.left ⧸
  (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
    (Fin 3 → ℤ)) →+ ℝ)
  (hℓXt : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) g).2.1.2.2, x ≠ 0 → 0 < ℓXt x)
  (hiXt : ℓXt ∈ @interior _
  (TopologicalSpace.induced (fun f : _ →+ ℝ => (f : _ → ℝ)) inferInstance)
  {f | ∀ c : (equivariantCurveLattice ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g).2.1.2.2, 0 ≤ f c.val})
  (db : {a : ℕ // 0 < a} → ℕ)


/-- The actual blowup coefficient map on a curve monomial, with its Laurent exponent
and its ordinary curve pushforward. -/
theorem finiteSlice_blowup_curve_reading
  (AX : InvertibleSheaf X.scheme) (hAX : IsAmple X.scheme AX)
  (AXt : InvertibleSheaf (smoothCenterBlowupVariety X I r hr hcodim).scheme)
  (hAXt : IsAmple (smoothCenterBlowupVariety X I r hr hcodim).scheme AXt)
  (LX : ℕ) (φX : Module.Basis (Fin (LX + 1)) ℚ (DirectSum ℕ (fun n =>
    Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n)))
  (eX : Fin (LX + 1) → ℕ) (hφX : ∀ i, ∃ a, φX i = DirectSum.of _ (eX i) a)
  (hunitX : φX 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
    (TopCat.of (ComplexPoint X.over))))
  (jX : Fin (LX + 1) → {a : ℕ // 0 < a}) (hjX : Function.Injective jX)
  (hdegreeX : ∀ i, db (jX i) = eX i)
  (LXt : ℕ) (φXt : Module.Basis (Fin (LXt + 1)) ℚ (DirectSum ℕ (fun n =>
    Singular.Cohomology ℚ (TopCat.of
      (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over)) n)))
  (eXt : Fin (LXt + 1) → ℕ) (hφXt : ∀ i, ∃ a, φXt i = DirectSum.of _ (eXt i) a)
  (hunitXt : φXt 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
    (TopCat.of (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over))))
  (jXt : Fin (LXt + 1) → {a : ℕ // 0 < a}) (hjXt : Function.Injective jXt)
  (hdegreeXt : ∀ i, db (jXt i) = eXt i)
  [IsProper I.blowUpπ] [IsProper (I.blowUpπ ≫ X.over.hom)]
  (d : effectiveNumericalCurveClasses (smoothCenterBlowupVariety X I r hr hcodim).over.hom) :
  letI : CommRing (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.1
  letI : Algebra ℂ (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.2.1
  let x := ((((blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.2.2.2.2.1).1.hom).toRingHom.comp
      (coefficientExtensions X I r hr hcodim g ω ℓX hℓX hiX ℓXt hℓXt hiXt db
        AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
        LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt).2)
      (actualZBulkCurveMonomial (smoothCenterBlowupVariety X I r hr hcodim)
        AXt hAXt LXt φXt eXt hφXt hunitXt d)
  let tc := blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω db
  ∀ (u : coneBulkCompletedAlgebra tc.2.2.2), HEq x u →
    ∀ c mb m k, (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 m k
      (coneBulkCoefficient tc.2.2.2 c mb u) =
        ∑ᶠ δ : effectiveNumericalCurveClasses (smoothCenterBlowupVariety X I r hr hcodim).over.hom,
          if c.val = (properNumericalCurvePushforward I.blowUpπ
            (rfl : I.blowUpπ ≫ X.over.hom = I.blowUpπ ≫ X.over.hom) δ.val, 0) ∧ mb = (0, ∅) ∧
            m = 0 ∧ k = (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ) *
              degreeOnNumericalQuotient (smoothCenterBlowupVariety X I r hr hcodim).over.hom
                g.ordinaryCartier.toInvertibleSheaf.dual δ.val
          then Pi.single d (1 : ℂ) δ else 0 := by
  classical
  let _ : CommRing (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.1
  let _ : Algebra ℂ (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.2.1
  intro x tc u hxu c mb m k
  have hmem := novikovSingle_one_mem_novikovRing
    (smoothCenterBlowupVariety X I r hr hcodim) AXt hAXt d
  have hmon : (actualNovikovToBulk (smoothCenterBlowupVariety X I r hr hcodim) AXt hAXt
      LXt φXt eXt hφXt hunitXt).hom ⟨_, hmem⟩ =
      actualZBulkCurveMonomial (smoothCenterBlowupVariety X I r hr hcodim)
        AXt hAXt LXt φXt eXt hφXt hunitXt d := by
    exact actualNovikovToBulk_hom_single (smoothCenterBlowupVariety X I r hr hcodim)
      AXt hAXt LXt φXt eXt hφXt hunitXt d hmem
  have hyx : (((blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.2.2.2.2.1).1.hom
      ((coefficientExtensions X I r hr hcodim g ω ℓX hℓX hiX ℓXt hℓXt hiXt db
        AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
        LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt).2
        ((actualNovikovToBulk (smoothCenterBlowupVariety X I r hr hcodim) AXt hAXt
          LXt φXt eXt hφXt hunitXt).hom ⟨_, hmem⟩))) = x := by
    rw [hmon]
    rfl
  have hpair := coefficientExtensions_blowup_novikov_coefficient X I r hr hcodim g ω
    ℓX hℓX hiX ℓXt hℓXt hiXt db AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
    LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt ⟨_, hmem⟩ u ((heq_of_eq hyx).trans hxu) c mb m k
  simpa only [TauCeti.NovikovSeries.coeff_single] using hpair.2

end HodgeAtoms
