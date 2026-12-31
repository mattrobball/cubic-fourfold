module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.evaluated_cup_at_zero.basis_product_zero_restriction.correlator_zero
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry

namespace HodgeAtoms

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration
open LinearMap (BilinForm)

open BlowupCoefficientRings CurveEnergyAndConeFiltrations
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
  (AmpleRealDivisorClass)

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I

section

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

local notation "𝔸" => (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.1

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] quantumPoincareBasis blowupTargetCompletion blowupLaurent
attribute [local irreducible] bulkCorrelatorCoefficient cochainModelComparison

/-- The data hidden inside `admissibleSubstitution`: the target structure, and the curve
pairing, curve coefficients and reduced coefficients with their values at the class zero. -/
theorem admissibleSubstitution_data
    {Y : SmoothProjectiveComplexVariety}
    {E : InvertibleSheaf Y.scheme} {hE : IsAmple Y.scheme E} {L : ℕ}
    {φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)}
    {deg : Fin (L + 1) → ℕ} {hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a}
    {hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over)))}
    {Fc : actualZBulkSeriesRing Y E hE L φ deg hφ hunit →+* 𝔸}
    {hFc : IsLaurentCoefficientMap X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      Y E hE L φ deg hφ hunit Fc}
    {grading : ℤ × ZMod 2 → Submodule ℂ 𝔸} [GradedRing grading]
    [SupercommutativeAlgebra 𝔸 grading]
    {𝒜 : ZMod 2 → Submodule ℂ 𝔸} [GradedAlgebra 𝒜]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {𝒱 : ZMod 2 → Submodule ℂ V} [DirectSum.Decomposition 𝒱]
    {F : ℕ → Ideal 𝔸}
    {φℂ : Module.Basis (Fin (L + 1)) ℂ V}
    {B : BilinForm ℂ V}
    {d_dual : Fin (L + 1) → V}
    {hcoh : ∃ e : V ≃ₗ[ℂ]
        (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n),
      (∀ j, e (φℂ j) = (quantumPoincareBasis Y φ).1 j) ∧
      (∀ j, e (d_dual j) = (quantumPoincareBasis Y φ).2.1 j) ∧
      (∀ x y, B x y = (quantumPoincareBasis Y φ).2.2 (e x) (e y))}
    {BA : (𝔸 ⊗[ℂ] V) →+ (𝔸 ⊗[ℂ] V) →+ 𝔸}
    {u : Fin (L + 1) → 𝔸}
    {h : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) = 2} → ℂ}
    {v : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) = 2} → 𝔸}
    {u' : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2} → 𝔸}
    {exp_v : Multiplicative (effectiveNumericalCurveClasses Y.over.hom) → 𝔸}
    {c_eval : Fin (L + 1) → Fin (L + 1) → Fin (L + 1) → 𝔸}
    {star : (𝔸 ⊗[ℂ] V) →+ (𝔸 ⊗[ℂ] V) →+ (𝔸 ⊗[ℂ] V)}
    (hadm : admissibleSubstitution X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      Y E hE L φ deg hφ hunit Fc hFc grading 𝒜 𝒱 F φℂ B d_dual hcoh BA u h v u' exp_v
      c_eval star) :
    IsBlowupTargetStructure (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db grading 𝒜 F u ∧
    ∃ (pair : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) = 2} →
        Multiplicative (effectiveNumericalCurveClasses Y.over.hom) → ℂ)
      (c_Y : Multiplicative (effectiveNumericalCurveClasses Y.over.hom) → 𝔸)
      (a : Fin (L + 1) → Fin (L + 1) → Fin (L + 1) →
        Multiplicative (effectiveNumericalCurveClasses Y.over.hom) →
        ({l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2} → ℕ) → ℂ),
      (∀ l, pair l 1 = 0) ∧
      (∀ d, c_Y d = Fc (actualZBulkCurveMonomial Y E hE L φ deg hφ hunit
        (Multiplicative.toAdd d))) ∧
      (∀ i j k, a i j k 1 0 =
        bulkCorrelatorCoefficient Y (⇑φ) deg hφ i j k 0 (fun _ => 0)) ∧
      (∀ i j k I, I ≠ 0 → a i j k 1 I = 0) ∧
      Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution.filteredActualQuantumCoefficientSubstitution
        grading 𝒜 𝒱 F φℂ 0 (fun j => (deg j : ℤ)) B d_dual BA pair c_Y a u h v u' exp_v
        c_eval star := by
  rw [admissibleSubstitution.eq_def] at hadm
  obtain ⟨hstr, hfil⟩ := hadm
  refine ⟨hstr, _, _, _, ?_, ?_, ?_, ?_, hfil⟩
  · intro l
    simp only [toAdd_one, ZeroMemClass.coe_zero, map_zero]
  · intro d
    rfl
  · intro i j k
    simp only [toAdd_one]
    refine (if_pos fun t _ => ?_).trans ?_
    · exact Nat.zero_le 1
    congr 1
    funext t
    split_ifs <;> rfl
  · intro i j k I hI
    simp only [toAdd_one]
    split_ifs with h
    · refine bulkCorrelatorCoefficient_zero_class Y (⇑φ) deg hφ i j k _ (fun h0 => hI ?_)
      funext t
      have h1 := congrFun h0 t.1
      simpa only [dif_pos t.2, Pi.zero_apply] using h1
    · rfl

end

end HodgeAtoms
