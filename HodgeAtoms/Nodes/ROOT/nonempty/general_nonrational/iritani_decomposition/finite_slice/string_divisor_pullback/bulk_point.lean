module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsConeBulkCoefficientLimit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_statement.actual_structure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_statement.admissible_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_pullback.quantum_poincare_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_actual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_pullback.bulk_basis_conditions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_pullback.degree_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.bulk_coordinate_limit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.structure_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_statement.admissible_point.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupLaurentZFree.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers

public noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry

namespace HodgeAtoms

open BlowupCoefficientRings CurveEnergyAndConeFiltrations
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring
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
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I

section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] oneCycleGroup equivariantCurveLattice
attribute [local irreducible] blowupTargetCompletion blowupLaurent degreewiseBulkCoordinateCompletion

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

local notation "Tc" => (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) g ω db)

/-- A linear combination of presented bulk parameters along a homogeneous family is
admissible when curve monomials have finite support modulo each ideal at each degree. -/
theorem admissiblePoint_of_bulkCoordinates
    {grading : ℤ × ZMod 2 → Submodule ℂ 𝔸} [GradedRing grading]
    [SupercommutativeAlgebra 𝔸 grading]
    {𝒜 : ZMod 2 → Submodule ℂ 𝔸} [GradedAlgebra 𝒜]
    {F : ℕ → Ideal 𝔸}
    (hG : IsActualConeBulkStructure
      (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω db).2.2.2
      ((eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)).toAlgEquiv)
      grading 𝒜 F)
    {Y : SmoothProjectiveComplexVariety}
    {E : InvertibleSheaf Y.scheme} {hE : IsAmple Y.scheme E} {L : ℕ}
    {φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)}
    {deg : Fin (L + 1) → ℕ} {hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a}
    {hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over)))}
    {Fc : actualZBulkSeriesRing Y E hE L φ deg hφ hunit →+* 𝔸}
    (hFc : IsLaurentCoefficientMap X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      Y E hE L φ deg hφ hunit Fc)
    {Iota : Type} [Fintype Iota]
    (bs : Iota → ⨁ q : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) q)
    (δ : Iota → ℕ)
    (hbs : ∀ i q, q ≠ δ i → (bs i) q = 0)
    (b : {a : ℕ // 0 < a} → 𝔸)
    (hcoords : ∃ (τ : TopologicalSpace 𝔸) (z a : 𝔸) (Q : Tc.1 → 𝔸),
      LaurentConeBulkCoordinatesOn _ (blowupLaurent ℂ (r : ℤ)) Tc.1 Tc.2.1 Tc.2.2.1 db
        Tc.2.2.2 𝔸 τ z a Q b)
    (j : Iota → {a : ℕ // 0 < a}) (hj : ∀ i, db (j i) = δ i)
    (hcurve : ∀ c : effectiveNumericalCurveClasses Y.over.hom,
      Fc (actualZBulkCurveMonomial Y E hE L φ deg hφ hunit c) ∈
        grading (actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left) c, 0))
    (hcfin : ∀ (m : ℕ) (n : ℤ),
      {c | Fc (actualZBulkCurveMonomial Y E hE L φ deg hφ hunit c) ∉ F m ∧
        actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left) c = n}.Finite) :
    IsAdmissiblePoint X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F hFc
      (∑ i, bs i ⊗ₜ[ℂ] b (j i)) := by
  classical
  letI := (blowupLaurent ℂ (r : ℤ)).commRing
  letI := (blowupLaurent ℂ (r : ℤ)).algebra
  let phiC : Module.Basis (Fin (L + 1)) ℂ
      (⨁ q : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) q) :=
    (quantumPoincareBasis Y φ).1
  have hphi : ∀ l q, q ≠ deg l → (phiC l) q = 0 := by
    intro l q hq
    exact quantumPoincareBasis_fst_degree_zero Y φ deg hφ l q hq
  let tc := blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω db
  let iA := eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)
  obtain ⟨τ, z, a, Q, hcoords⟩ := hcoords
  have hA := blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db
  have h1 : (1 : (blowupLaurent ℂ (r : ℤ)).carrier) ∈ blowupLaurentZFree ℂ (r : ℤ) := by
    rw [mem_blowupLaurentZFree_iff]
    intro m hm k
    let p := (blowupLaurent ℂ (r : ℤ)).presentation
    exact (laurentCoefficient_one p m k).trans (if_neg (fun h => hm.ne' h.1))
  obtain ⟨hwtpos, hwtfin⟩ := blowupTargetCompletion_weight_bounds (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω db
  have package := bulkLinear_basis_conditions_of_coordinates
    (blowupLaurent ℂ (r : ℤ)) tc.2.2.2 hA phiC deg hphi bs δ hbs grading 𝒜 F hG
    hwtpos hwtfin τ z a Q b hcoords (blowupLaurentZFree ℂ (r : ℤ)) h1 j hj
  refine package.elim fun u hu0 => ?_
  have hu := hu0.2.1
  have hzu := hu0.2.2.1
  have hnil := hu0.2.2.2
  have htarget : BlowupCoefficientRings.IsBlowupTargetStructure (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db grading 𝒜 F u := by
    exact (isBlowupTargetStructure_iff (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db
      grading 𝒜 F u).mpr ⟨hG, hzu⟩
  have hdiv : ∀ l : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) = 2},
      ∃ (h : ℂ) (v : 𝔸),
        u l.1 = algebraMap ℂ 𝔸 h + v ∧ ∀ m, ∃ n₀, ∀ n ≥ n₀, v ^ n ∈ F m := by
    intro l
    exact ⟨0, u l.1, by rw [map_zero, zero_add], hnil l.1⟩
  have hterm : ∀ (i j k : Fin (L + 1)) (m : ℕ),
      {p : effectiveNumericalCurveClasses Y.over.hom ×
          ({l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2} → ℕ) |
        reducedCorrelatorCoefficient Y φ deg hφ i j k p.1 p.2 ≠ 0 ∧
          Fc (actualZBulkCurveMonomial Y E hE L φ deg hφ hunit p.1) *
            (((Finset.univ : Finset {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2}).sort
              (· ≤ ·)).map (fun l => (u l.1) ^ (p.2 l))).prod ∉ F m}.Finite := by
    intro i j k m
    have hpar := hG.grading_le tc.2.2.2 iA.toAlgEquiv grading 𝒜 F
    exact termFinite_of_curveDegreeFinite (A := 𝔸) 𝒜 (hG.supercommute tc.2.2.2 iA.toAlgEquiv grading 𝒜 F)
      Y φ deg hφ i j k (F m) u (fun l => hpar (2 - (deg l : ℤ)) ((deg l : ℤ) : ZMod 2) (u l) (hu l)) (fun l => hnil l m)
      (fun c => Fc (actualZBulkCurveMonomial Y E hE L φ deg hφ hunit c))
      (fun c => hpar (actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left) c) 0
        (Fc (actualZBulkCurveMonomial Y E hE L φ deg hφ hunit c)) (hcurve c)) (hcfin m)
  obtain ⟨s, hs⟩ := parameterSubstitutionData_exists (X := X) (Z := Z) (I := I) (eZ := eZ)
    (r := r) (hr := hr) (hcodim := hcodim) (g := g) (ω := ω) (N := N) (hN := hN)
    (ℓX := ℓX) (hℓX := hℓX) (hiX := hiX) (ℓXt := ℓXt) (hℓXt := hℓXt) (hiXt := hiXt) (db := db)
    (grading := grading) (𝒜 := 𝒜) (F := F) (Y := Y) (E := E) (hE := hE) (L := L)
    (φ := φ) (deg := deg) (hφ := hφ) (hunit := hunit) (Fc := Fc) hFc u hu htarget hdiv hcurve hterm
  apply (isAdmissiblePoint_iff X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
    (grading := grading) (𝒜 := 𝒜) (F := F) hFc _).mpr
  refine ⟨s, ?_⟩
  rw [hs]
  exact hu0.1

end

end HodgeAtoms
