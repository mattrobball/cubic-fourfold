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
attribute [local irreducible] admissibleParameterPullback smoothCenterBlowupVariety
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


theorem curveMonomial_bulkSupport_ofBlowup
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
  (d : effectiveNumericalCurveClasses (smoothCenterBlowupVariety X I r hr hcodim).over.hom) :
  letI : CommRing (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.1
  letI : Algebra ℂ (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.2.1
  ∀ c mb, mb ≠ (0, ∅) → coneBulkCoefficient
    (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db).2.2.2 c mb
      (((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B))
      (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)))
      ((((blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.2.2.2.2.1).1.hom).toRingHom.comp
      (coefficientExtensions X I r hr hcodim g ω ℓX hℓX hiX ℓXt hℓXt hiXt db
        AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
        LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt).2
      (actualZBulkCurveMonomial (smoothCenterBlowupVariety X I r hr hcodim)
        AXt hAXt LXt φXt eXt hφXt hunitXt d))) = 0 := by
  classical
  letI : CommRing (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.1
  letI : Algebra ℂ (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.2.1
  refine fun c mb hmb => ?_
  refine (blowupLaurent ℂ (r : ℤ)).2.2.2.2.eq_zero_of_coefficient _ ?_
  intro m k
  have hphi : IsProper I.blowUpπ := by
    let := LocallyOfFiniteType.isLocallyNoetherian X.over.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  have hXtprop : IsProper (I.blowUpπ ≫ X.over.hom) :=
    inferInstanceAs (IsProper (I.blowUpπ ≫ X.over.hom))
  haveI := hphi
  haveI := hXtprop
  let x := ((((blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.2.2.2.2.1).1.hom).toRingHom.comp
      (coefficientExtensions X I r hr hcodim g ω ℓX hℓX hiX ℓXt hℓXt hiXt db
        AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
        LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt).2)
      (actualZBulkCurveMonomial (smoothCenterBlowupVariety X I r hr hcodim)
        AXt hAXt LXt φXt eXt hφXt hunitXt d)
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
  let y' :=
    (((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B))
      (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db))) x)
  have hy' : HEq
      (((blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.2.2.2.2.1).1.hom
      ((coefficientExtensions X I r hr hcodim g ω ℓX hℓX hiX ℓXt hℓXt hiXt db
        AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
        LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt).2
        ((actualNovikovToBulk (smoothCenterBlowupVariety X I r hr hcodim) AXt hAXt
          LXt φXt eXt hφXt hunitXt).hom ⟨_, hmem⟩))) y' :=
    (heq_of_eq hyx).trans
      (heq_eqToIso_toAlgEquiv (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db) _)
  have hpair := coefficientExtensions_blowup_novikov_coefficient X I r hr hcodim g ω
    ℓX hℓX hiX ℓXt hℓXt hiXt db AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
    LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt ⟨_, hmem⟩ y' hy' c mb m k
  refine hpair.2.trans ?_
  exact finsum_ite_eq_zero_of_forall_not _ _ (fun δ hP => hmb hP.2.1)

end HodgeAtoms
