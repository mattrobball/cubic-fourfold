module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsConeBulkCoefficientLimit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_statement.actual_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_statement.admissible_point
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_statement.admissible_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_pullback.quantum_poincare_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_pullback.graded_basis_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_pullback.novikov_substitution_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.graded_series_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.zfree_limit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.divisor_split
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.curve_term_finiteness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion.api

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
attribute [local irreducible] AlgCat.instRingObjForgetAlgHomCarrier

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

/-- A homogeneous family of elements of the completed coefficient algebra with `z`-free
coefficient limits gives an admissible point, once its basis coordinates are homogeneous and the
curve monomials satisfy the homogeneity and finiteness conditions. -/
theorem admissiblePoint_of_homogeneous_zfree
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
    (t : Iota → 𝔸)
    (ht : ∀ i, t i ∈ grading (2 - (δ i : ℤ), ((δ i : ℤ) : ZMod 2)))
    (hz : ∀ i, IsConeBulkCoefficientLimit
      (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω db).2.2.2
      (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)).toAlgEquiv
      (blowupLaurentZFree ℂ (r : ℤ)) (t i))
    (hcurve : ∀ c : effectiveNumericalCurveClasses Y.over.hom,
      Fc (actualZBulkCurveMonomial Y E hE L φ deg hφ hunit c) ∈
        grading (actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left) c, 0))
    (hcfin : ∀ m : ℕ,
      {c | Fc (actualZBulkCurveMonomial Y E hE L φ deg hφ hunit c) ∉ F m}.Finite) :
    IsAdmissiblePoint X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F hFc
      (∑ i, bs i ⊗ₜ[ℂ] t i) := by
  classical
  let phiC : Module.Basis (Fin (L + 1)) ℂ
      (⨁ q : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) q) :=
    (quantumPoincareBasis Y φ).1
  have hphi : ∀ l q, q ≠ deg l → (phiC l) q = 0 := by
    intro l q hq
    exact quantumPoincareBasis_fst_degree_zero Y φ deg hφ l q hq
  let u : Fin (L + 1) → 𝔸 := fun l => ∑ i, phiC.repr (bs i) l • t i
  obtain ⟨hu, hsum⟩ := graded_basis_change phiC deg hphi bs δ hbs grading t ht
  have hsum' : (∑ l : Fin (L + 1), phiC l ⊗ₜ[ℂ] u l) =
      ∑ i : Iota, bs i ⊗ₜ[ℂ] t i := hsum
  let tc := blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω db
  let eA : 𝔸 ≃ₐ[ℂ] coneBulkCompletedAlgebra tc.2.2.2 :=
    (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)).toAlgEquiv
  have hGactual : IsActualConeBulkStructure
      (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω db).2.2.2
      ((eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)).toAlgEquiv)
      grading 𝒜 F := hG
  have hGactual' : IsActualConeBulkStructure tc.2.2.2 eA grading 𝒜 F := hG
  obtain ⟨hwtpos, hwtfin⟩ := blowupTargetCompletion_weight_bounds (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω db
  have hzu : ∀ l, IsConeBulkCoefficientLimit tc.2.2.2 eA
      (blowupLaurentZFree ℂ (r : ℤ)) (u l) := by
    intro l
    have h := isConeBulkCoefficientLimit_sum tc.2.2.2 eA (blowupLaurentZFree ℂ (r : ℤ))
      Finset.univ (fun i => phiC.repr (bs i) l) t (fun i _ => hz i)
    simpa [u] using h
  have htarget : BlowupCoefficientRings.IsBlowupTargetStructure (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db grading 𝒜 F u := by
    exact (isBlowupTargetStructure_iff (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db
      grading 𝒜 F u).mpr ⟨hGactual, hzu⟩
  have hdiv : ∀ l : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) = 2},
      ∃ (h : ℂ) (v : 𝔸),
        u l.1 = algebraMap ℂ 𝔸 h + v ∧ ∀ m, ∃ n₀, ∀ n ≥ n₀, v ^ n ∈ F m := by
    intro l
    have hmem0 : u l.1 ∈ grading (0, 0) := by
      have h := hu l.1
      rw [l.2.2] at h
      simpa [zmod2_two_eq_zero] using h
    obtain ⟨h, v, hsplit, -, htend⟩ :=
      exists_const_add_pow_tendsto_of_isConeBulkCoefficientLimit (r : ℤ) tc.2.2.2 eA
        grading 𝒜 F hGactual hwtpos hwtfin (u l.1) hmem0 (hzu l.1)
    exact ⟨h, v, hsplit, htend⟩
  have hterm : ∀ (i j k : Fin (L + 1)) (m : ℕ),
      {p : effectiveNumericalCurveClasses Y.over.hom ×
          ({l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2} → ℕ) |
        reducedCorrelatorCoefficient Y φ deg hφ i j k p.1 p.2 ≠ 0 ∧
          Fc (actualZBulkCurveMonomial Y E hE L φ deg hφ hunit p.1) *
            (((Finset.univ : Finset {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2}).sort
              (· ≤ ·)).map (fun l => (u l.1) ^ (p.2 l))).prod ∉ F m}.Finite := by
    intro i j k m
    exact termFinite_of_hcurve (blowupLaurent ℂ (r : ℤ)) tc.2.2.2 eA grading 𝒜 F hGactual
      Y E hE L φ deg hφ hunit Fc u hcurve hcfin i j k m
  obtain ⟨s, hs⟩ := parameterSubstitutionData_exists (X := X) (Z := Z) (I := I) (eZ := eZ)
    (r := r) (hr := hr) (hcodim := hcodim) (g := g) (ω := ω) (N := N) (hN := hN)
    (ℓX := ℓX) (hℓX := hℓX) (hiX := hiX) (ℓXt := ℓXt) (hℓXt := hℓXt) (hiXt := hiXt) (db := db)
    (grading := grading) (𝒜 := 𝒜) (F := F) (Y := Y) (E := E) (hE := hE) (L := L)
    (φ := φ) (deg := deg) (hφ := hφ) (hunit := hunit) (Fc := Fc) hFc u hu htarget hdiv hcurve hterm
  unfold IsAdmissiblePoint
  refine ⟨s, ?_⟩
  rw [hs]
  exact hsum'

end

end HodgeAtoms
