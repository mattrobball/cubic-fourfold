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
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open Nodes.«def».proper_numerical_curve_pushforward

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] admissibleParameterPullback smoothCenterBlowupVariety
attribute [local irreducible] oneCycleGroup
attribute [local irreducible] equivariantCurveLattice laurentQuantumModules
attribute [local irreducible] novikovRing zBulkSeriesRing
attribute [local irreducible] blowupTargetCompletion blowupLaurent degreewiseBulkCoordinateCompletion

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


theorem curveMonomial_bulkSupport_ofCenter
  (AZ : InvertibleSheaf Z.scheme) (hAZ : IsAmple Z.scheme AZ)
  (Lz : ℕ) (φZ : Module.Basis (Fin (Lz + 1)) ℚ (DirectSum ℕ (fun n =>
    Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
  (eZ2 : Fin (Lz + 1) → ℕ) (hφZ : ∀ i, ∃ a, φZ i = DirectSum.of _ (eZ2 i) a)
  (hunitZ : φZ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
    (TopCat.of (ComplexPoint Z.over))))
  (jZ : Fin (Lz + 1) → {a : ℕ // 0 < a}) (hjZ : Function.Injective jZ)
  (hdZ : ∀ i, db (jZ i) = eZ2 i)
  (d : effectiveNumericalCurveClasses Z.over.hom) :
  letI : CommRing (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.1
  letI : Algebra ℂ (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.2.1
  ∀ c mb, mb ≠ (0, ∅) → coneBulkCoefficient
    (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db).2.2.2 c mb
      (((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B))
      (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)))
      (centerCoefficientExtensionHom X Z I eZ r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω N hN AZ hAZ Lz φZ eZ2 hφZ hunitZ db jZ hjZ hdZ
      ℓX hℓX ℓXt hℓXt (actualZBulkCurveMonomial Z AZ hAZ Lz φZ eZ2 hφZ hunitZ d))) = 0 := by
  classical
  letI : CommRing (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.1
  letI : Algebra ℂ (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.2.1
  refine fun c mb hmb => ?_
  refine (blowupLaurent ℂ (r : ℤ)).2.2.2.2.eq_zero_of_coefficient _ ?_
  intro m k
  have hιZ : IsProper (eZ.hom.left ≫ I.subschemeι) := by infer_instance
  have hbase : (eZ.hom.left ≫ I.subschemeι) ≫ X.over.hom = Z.over.hom := by
    rw [Category.assoc]
    exact Over.w eZ.hom
  set x := centerCoefficientExtensionHom X Z I eZ r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω N hN AZ hAZ Lz φZ eZ2 hφZ hunitZ db jZ hjZ
    hdZ ℓX hℓX ℓXt hℓXt (actualZBulkCurveMonomial Z AZ hAZ Lz φZ eZ2 hφZ hunitZ d) with hx
  have hmem := novikovSingle_one_mem_novikovRing Z AZ hAZ d
  have hmon : (actualNovikovToBulk Z AZ hAZ Lz φZ eZ2 hφZ hunitZ).hom ⟨_, hmem⟩ =
      actualZBulkCurveMonomial Z AZ hAZ Lz φZ eZ2 hφZ hunitZ d := by
    exact actualNovikovToBulk_hom_single Z AZ hAZ Lz φZ eZ2 hφZ hunitZ d hmem
  have hyx : centerCoefficientExtensionHom X Z I eZ r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω N hN AZ hAZ Lz φZ eZ2 hφZ hunitZ db jZ hjZ
      hdZ ℓX hℓX ℓXt hℓXt ((actualNovikovToBulk Z AZ hAZ Lz φZ eZ2 hφZ hunitZ).hom ⟨_, hmem⟩) =
      x := by
    rw [hx, hmon]
  let y' :=
    (((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B))
      (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db))) x)
  have hy' : HEq
      (centerCoefficientExtensionHom X Z I eZ r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω N hN AZ hAZ Lz φZ eZ2 hφZ hunitZ db jZ hjZ
        hdZ ℓX hℓX ℓXt hℓXt ((actualNovikovToBulk Z AZ hAZ Lz φZ eZ2 hφZ hunitZ).hom ⟨_, hmem⟩))
      y' :=
    (heq_of_eq hyx).trans
      (heq_eqToIso_toAlgEquiv (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db) _)
  have hpair := centerCoefficientExtensionHom_novikov_coefficient X Z I eZ r hr hcodim
    g ω N hN ℓX hℓX ℓXt hℓXt db
    AZ hAZ Lz φZ eZ2 hφZ hunitZ jZ hjZ hdZ
    (fun δ => properNumericalCurvePushforward (eZ.hom.left ≫ I.subschemeι) hbase δ.1)
    (fun δ => (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ) / ((r - 1 : ℕ) : ℤ) *
      degreeOnNumericalQuotient Z.over.hom
        ((FiniteLocallyFreeSheaf.determinant Z.scheme r).obj N) δ.1)
    hbase (fun _ => rfl)
    (fun δ => sub_one_mul_ramificationStride r hr (by exact_mod_cast hr) _)
    ⟨_, hmem⟩ _ rfl y' hy' c mb m k
  rw [hpair.2]
  exact finsum_ite_eq_zero_of_forall_not _ _ (fun δ hP => hmb hP.2.1)

end HodgeAtoms
