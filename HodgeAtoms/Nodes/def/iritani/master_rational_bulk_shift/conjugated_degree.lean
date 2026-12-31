module

public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift
public import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra_public.monomialBidegree
import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift.api
import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift.degree
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_operator.degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj DirectSum

namespace HodgeAtoms

set_option quotPrecheck false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Index" => {a : ℕ // 0 < a}

/-- An element whose image under a degree-preserving map is homogeneous can be replaced by its
homogeneous component without changing the image. -/
private theorem exists_piece_of_map_mem {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B]
    [Module ℂ B] (GA : TauCeti.InternalGrading ℂ A ℤ) (GB : TauCeti.InternalGrading ℂ B ℤ)
    (φ : A →ₗ[ℂ] B) (hφ : ∀ n, GA.piece n ≤ (GB.piece n).comap φ) (n : ℤ) (x : A)
    (hx : φ x ∈ GB.piece n) : ∃ y ∈ GA.piece n, φ y = φ x := by
  obtain ⟨v, rfl⟩ := GA.isInternal.2 x
  let ψ : (⨁ i, GA.piece i) →+ ⨁ i, GB.piece i :=
    DirectSum.map fun i => (φ.restrict (hφ i)).toAddMonoidHom
  have hψ : ∀ u, DirectSum.coeAddMonoidHom GB.piece (ψ u) =
      φ (DirectSum.coeAddMonoidHom GA.piece u) := by
    intro u
    induction u using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero, map_zero, map_zero]
    | of i a =>
      rw [DirectSum.coeAddMonoidHom_of, DirectSum.map_of, DirectSum.coeAddMonoidHom_of]
      rfl
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  have h : ψ v = DirectSum.of (fun i => GB.piece i) n ⟨_, hx⟩ :=
    GB.isInternal.1 ((hψ v).trans (DirectSum.coeAddMonoidHom_of GB.piece n ⟨_, hx⟩).symm)
  refine ⟨(v n : A), (v n).2, ?_⟩
  have h1 := congrArg (fun u => ((u n : GB.piece n) : B)) h
  dsimp only at h1
  rw [DirectSum.of_eq_same, DirectSum.map_apply] at h1
  exact h1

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

variable (ω : AmpleRealDivisorClass (W[X, I]).scheme) (degree : Index → ℕ)

local notation "Energy[" X ", " I ", " ω "]" =>
  (ampleCurveEnergy (W[X, I]).structureMap ω).comp (D[X, I]).subtype
local notation "L[" X ", " I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ
local notation "Grading[" X ", " I "]" =>
  (⟨localizedBorelLoopDegree F[X, I] ℂ, localizedBorelLoopDegree_isInternal F[X, I] ℂ⟩ :
    TauCeti.InternalGrading ℂ L[X, I] ℤ)
local notation "C[" X ", " I ", " ω ", " degree "]" =>
  gradedNovikovBulkCompletion ℂ L[X, I] Grading[X, I] D[X, I] (novikovCurveDegree W[X, I])
    Energy[X, I, ω] degree
local notation "BulkMonomial[" degree "]" =>
  (({a : Index // Even (degree a)} →₀ ℕ) × Finset {a : Index // Odd (degree a)})
local notation "coeff[" X ", " I ", " ω ", " degree "]" =>
  gradedNovikovBulkCoeff ℂ L[X, I] Grading[X, I] D[X, I] (novikovCurveDegree W[X, I])
    Energy[X, I, ω] degree

variable (bulk : Index → @BorelCohomologyRing F[X, I] inferInstance (masterTargetMulAction g)
    (masterTarget_continuousSMul g) ℂ inferInstance)
  (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0)

/-- The conjugated unit shift, or its conjugated inverse, takes a homogeneous series of polynomial
loops to a series whose coefficients are the images of homogeneous polynomial loops of weight two
higher. -/
theorem exists_homogeneous_conjugated_shift :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (k : ℤ), k = 1 ∨ k = -1 → ∀ (w : ℤ)
      (f : gradedNovikovBulkCompletion ℂ (BorelLoopCohomologyRing F[X, I] ℂ)
        (borelLoopIntegerGrading F[X, I]) D[X, I] (novikovCurveDegree W[X, I]) Energy[X, I, ω] degree),
      (∀ q m, gradedNovikovBulkCoeff ℂ (BorelLoopCohomologyRing F[X, I] ℂ)
          (borelLoopIntegerGrading F[X, I]) D[X, I] (novikovCurveDegree W[X, I]) Energy[X, I, ω]
          degree q m f ∈ (borelLoopIntegerGrading F[X, I]).piece
            (w - novikovCurveDegree W[X, I] q -
              (CountableSuperPolynomialAlgebra.monomialBidegree degree m).1)) →
      let M := @equivariantFundamentalSolutionEquiv W[X, I]
        (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g)
        (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk
      ∃ h : D[X, I] → BulkMonomial[degree] → BorelLoopCohomologyRing F[X, I] ℂ,
        (∀ q m, h q m ∈ (borelLoopIntegerGrading F[X, I]).piece
          (w + 2 - novikovCurveDegree W[X, I] q -
            (CountableSuperPolynomialAlgebra.monomialBidegree degree m).1)) ∧
        ∀ q m, borelLoopToRational F[X, I] (h q m) =
          coeff[X, I, ω, degree] q m (M.symm (masterRationalBulkShift X I r hr hcodim g ω degree k
            (M (rationalBulkLatticeInclusion F[X, I] D[X, I] (novikovCurveDegree W[X, I])
              Energy[X, I, ω] degree f)))) := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  refine fun k hk w f hf => ?_
  have hincl (u) (q : D[X, I]) (m : BulkMonomial[degree]) : coeff[X, I, ω, degree] q m
      (rationalBulkLatticeInclusion F[X, I] D[X, I] (novikovCurveDegree W[X, I])
        Energy[X, I, ω] degree u) = borelLoopToRational F[X, I]
          (gradedNovikovBulkCoeff ℂ (BorelLoopCohomologyRing F[X, I] ℂ)
            (borelLoopIntegerGrading F[X, I]) D[X, I] (novikovCurveDegree W[X, I]) Energy[X, I, ω]
            degree q m u) := by
    rw [rationalBulkLatticeInclusion_eq_map]
    exact gradedNovikovBulkMap_coeff _ _ _ _ _ _ _ _ u q m
  -- the conjugated shift stays in the lattice
  obtain ⟨u, hu⟩ : ∃ u, rationalBulkLatticeInclusion F[X, I] D[X, I] (novikovCurveDegree W[X, I])
      Energy[X, I, ω] degree u = masterConjugatedRationalBulkShift X I r hr hcodim g ω degree bulk
        hbulk k (rationalBulkLatticeInclusion F[X, I] D[X, I] (novikovCurveDegree W[X, I])
          Energy[X, I, ω] degree f) := by
    have h := (iritaniShiftPreservation X I r hr hcodim g ω degree bulk hbulk).2.2 f
    rcases hk with rfl | rfl
    · exact h.1
    · exact h.2
  rw [masterConjugatedRationalBulkShift_apply] at hu
  -- its coefficients have the shifted weight
  have hM := equivariantFundamentalSolutionEquiv_mem_degree W[X, I]
    (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk w
    (rationalBulkLatticeInclusion F[X, I] D[X, I] (novikovCurveDegree W[X, I])
      Energy[X, I, ω] degree f) fun q m => by
        rw [hincl]
        exact borelLoopLocalization_preservesDegree F[X, I] _ (hf q m)
  have hS := masterRationalBulkShift_mem_degree X I r hr hcodim g ω degree k w _ hM
  have hw : w + (2 * k - 4 * min 0 k) = w + 2 := by
    rcases hk with rfl | rfl <;> norm_num
  rw [hw] at hS
  have hdeg := equivariantFundamentalSolutionEquiv_symm_mem_degree W[X, I]
    (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk (w + 2) _ hS
  have hex (q : D[X, I]) (m : BulkMonomial[degree]) :=
    exists_piece_of_map_mem (borelLoopIntegerGrading F[X, I]) Grading[X, I]
      (borelLoopToRational F[X, I]) (borelLoopLocalization_preservesDegree F[X, I]) _
      (gradedNovikovBulkCoeff ℂ (BorelLoopCohomologyRing F[X, I] ℂ)
        (borelLoopIntegerGrading F[X, I]) D[X, I] (novikovCurveDegree W[X, I]) Energy[X, I, ω]
        degree q m u) (by rw [← hincl, hu]; exact hdeg q m)
  choose h hh hh' using hex
  exact ⟨h, hh, fun q m => by rw [hh', ← hincl, hu]⟩

end HodgeAtoms
