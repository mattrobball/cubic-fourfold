module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_statement.admissible_series_all
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_statement.admissible_series_all
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_statement.admissible_series_coordinates
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_statement.admissible_series_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_statement.admissible_series
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_statement.admissible_series
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_statement.actual_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.center_laurent_operators_presented
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_statement.admissible_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_statement.has_bulk_series
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry

namespace HodgeAtoms

open BlowupCoefficientRings CurveEnergyAndConeFiltrations
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Hℂ[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n

section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis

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
  (db : {a : ℕ // 0 < a} → ℕ)

local notation "𝔸[" l "," hl "," lt "," hlt "]" => (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr
  hcodim (standardProjectiveLineScalingAction Base) g ω l hl lt hlt db).2.2.2.1

local notation "X̃" => smoothCenterBlowupVariety X I r hr hcodim

attribute [local irreducible] blowupTargetCompletion

/-- What `HasAdmissibleSeries` says at one choice of the cone functionals, of the rational bases, of
the gradings and filtration of `𝔸` and of its coordinates `z, a, Q, b`. -/
theorem HasAdmissibleSeries.exists_elements
    {K IX IZ J : Type} [Fintype K] [Fintype IX] [Fintype IZ]
    (τIndex : K ↪ {a : ℕ // 0 < a}) (stride : ℤ)
    (basisT : K → Hℂ[X̃]) (basisX : IX → Hℂ[X]) (basisZ : IZ → Hℂ[Z])
    (uX : IX → (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db).1 → (K →₀ ℕ) → ℤ → ℂ)
    (uZ : J → IZ → (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db).1 → (K →₀ ℕ) → ℤ → ℂ)
    (H : HasAdmissibleSeries X Z I eZ r hr hcodim g ω N hN db τIndex stride
      basisT basisX basisZ uX uZ)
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
    (grading : ℤ × ZMod 2 → Submodule ℂ 𝔸[ℓX, hℓX, ℓXt, hℓXt]) [GradedRing grading]
    [SupercommutativeAlgebra 𝔸[ℓX, hℓX, ℓXt, hℓXt] grading]
    (𝒜 : ZMod 2 → Submodule ℂ 𝔸[ℓX, hℓX, ℓXt, hℓXt]) [GradedAlgebra 𝒜]
    (F : ℕ → Ideal 𝔸[ℓX, hℓX, ℓXt, hℓXt])
    (hstruct : IsActualBlowupTargetStructure X I r hr hcodim g ω db ℓX hℓX ℓXt hℓXt grading 𝒜 F)    (τ : TopologicalSpace 𝔸[ℓX, hℓX, ℓXt, hℓXt]) (z a : 𝔸[ℓX, hℓX, ℓXt, hℓXt])
    (Q : (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.1 → 𝔸[ℓX, hℓX, ℓXt, hℓXt]) (b : {k : ℕ // 0 < k} → 𝔸[ℓX, hℓX, ℓXt, hℓXt])
    (AX : InvertibleSheaf X.scheme) (hAX : IsAmple X.scheme AX)
    (AXt : InvertibleSheaf (X̃).scheme) (hAXt : IsAmple (X̃).scheme AXt)
    (LX : ℕ) (φX : Module.Basis (Fin (LX + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n)))
    (eX : Fin (LX + 1) → ℕ) (hφX : ∀ i, ∃ a, φX i = DirectSum.of _ (eX i) a)
    (hunitX : φX 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint X.over))))
    (jX : Fin (LX + 1) → {a : ℕ // 0 < a}) (hjX : Function.Injective jX)
    (hdegreeX : ∀ i, db (jX i) = eX i)
    (LXt : ℕ) (φXt : Module.Basis (Fin (LXt + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint (X̃).over)) n)))
    (eXt : Fin (LXt + 1) → ℕ) (hφXt : ∀ i, ∃ a, φXt i = DirectSum.of _ (eXt i) a)
    (hunitXt : φXt 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint (X̃).over))))
    (jXt : Fin (LXt + 1) → {a : ℕ // 0 < a}) (hjXt : Function.Injective jXt)
    (hdegreeXt : ∀ i, db (jXt i) = eXt i)
    (AZ : InvertibleSheaf Z.scheme) (hAZ : IsAmple Z.scheme AZ)
    (LZ : ℕ) (φZ : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
    (eC : Fin (LZ + 1) → ℕ) (hφZ : ∀ i, ∃ a, φZ i = DirectSum.of _ (eC i) a)
    (hunitZ : φZ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Z.over))))
    (jZ : Fin (LZ + 1) → {a : ℕ // 0 < a}) (hjZ : Function.Injective jZ)
    (hdZ : ∀ i, db (jZ i) = eC i)
    (hpres : CenterLaurentOperatorsPresented X Z I eZ r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω N hN AZ hAZ LZ φZ eC hφZ hunitZ
      db jZ hjZ hdZ ℓX hℓX ℓXt hℓXt τ z a Q b) :
  ∃ (tX : IX → 𝔸[ℓX, hℓX, ℓXt, hℓXt]) (tZ : J → IZ → 𝔸[ℓX, hℓX, ℓXt, hℓXt]),
    (∀ i, HasBulkSeries (blowupLaurent ℂ (r : ℤ))
      (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω db).2.2.2 τIndex stride (uX i)
      ((eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)).toAlgEquiv (tX i))) ∧
    (∀ j i, HasBulkSeries (blowupLaurent ℂ (r : ℤ))
      (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω db).2.2.2 τIndex stride (uZ j i)
      ((eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)).toAlgEquiv (tZ j i))) ∧
    IsAdmissiblePoint X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F
      (IsLaurentCoefficientMap.ofBlowup AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
        LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt)
      (∑ α, basisT α ⊗ₜ[ℂ] b (τIndex α)) ∧
    IsAdmissiblePoint X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F
      (IsLaurentCoefficientMap.ofX AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
        LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt)
      (∑ i, basisX i ⊗ₜ[ℂ] tX i) ∧
    ∀ j, IsAdmissiblePoint X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F
      (IsLaurentCoefficientMap.ofCenter AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ)
      (∑ i, basisZ i ⊗ₜ[ℂ] tZ j i) := by
  unfold HasAdmissibleSeries at H
  have H₁ := H ℓX hℓX hiX ℓXt hℓXt hiXt grading 𝒜 F hstruct τ z a Q b
  unfold HasAdmissibleSeriesForCoordinates at H₁
  have H₂ := H₁ AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX LXt φXt eXt hφXt hunitXt jXt
    hjXt hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ hpres
  unfold HasAdmissibleSeriesAt at H₂
  exact H₂

end

end HodgeAtoms
