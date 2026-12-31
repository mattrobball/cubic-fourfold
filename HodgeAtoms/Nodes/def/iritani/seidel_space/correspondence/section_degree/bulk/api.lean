module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.api
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreGrading
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.novikovCurveDegree
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.degree
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.section_degree.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_dim_eq.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.grading.api
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.homogeneity_apply
import HodgeAtoms.Nodes.«def».iritani.master_localized_seidel_shift.bulk_index_degree_sum
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
import Mathlib.Algebra.BigOperators.Fin

public noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "J" => {a : ℕ // 0 < a}
local notation "F[" Y "]" => ComplexPoint (SmoothProjectiveComplexVariety.over Y)

/-- A nonzero bulk section coefficient detects an effective section class with
the Novikov degree prescribed by both fibre degrees and the bulk bidegree. -/
theorem seidelSectionCoefficient_coeff_degree {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [ModObj (T).X Y.over] [MulAction ℂˣ F[Y]] [ContinuousSMul ℂˣ F[Y]]
    (E : SeidelVariety k Y) (degree : J → ℕ) (bulk : J → BorelCohomologyRing F[Y] ℂ)
    (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0) (odd : J → Bool)
    (sec : EquivariantNumericalCurveGroup Y.over)
    (mb : (({a : J // Even (degree a)} →₀ ℕ) × Finset {a : J // Odd (degree a)}))
    (n t : ℕ) (a₀ : SeidelFibreCohomology 0 F[Y]) (aInf : SeidelFibreCohomology k F[Y])
    (ha₀ : a₀ ∈ (seidelFibreGrading 0 F[Y]).piece (n : ℤ))
    (haInf : aInf ∈ (seidelFibreGrading k F[Y]).piece (t : ℤ))
    (m : Bool →₀ ℕ)
    (hm : (seidelSectionCoefficient E bulk odd sec (bulkIndexExponent mb) a₀ aInf).coeff m ≠ 0) :
    ∃ ε : effectiveNumericalCurveClasses E.variety.structureMap, E.IsSectionClass ε sec ∧
      2 * ((m true + m false : ℕ) : ℤ) =
        (n : ℤ) + 4 - novikovCurveDegree E.variety ε -
          (CountableSuperPolynomialAlgebra.monomialBidegree degree mb).1 +
          (t : ℤ) - 2 * (TopologicalSpace.dim Y.over.left : ℤ) := by
  classical
  let := seidelFibreAction 0 F[Y]
  let b := bulkIndexExponent (d := degree) mb
  let sign := torusBorelSign Bool F[Y]
  let A := fun r : ℕ => seidelGysinZero k F[Y] ((sign^[r]) a₀)
  let B := seidelGysinInfinity k F[Y] aInf
  let U := fun j : J => seidelBulkLift k F[Y] (bulk j)
  let tail := fun w : List J => w.map U ++ [B]
  let v := fun w : List J => A (w.countP odd) :: tail w
  let ev := fun w : List J => E.sectionCorrelator sec (v w)
  have hcoeff : (MvPolynomial.lcoeff ℂ m).restrictScalars ℚ
      (descendantBulkCoefficient odd b ev) ≠ 0 := hm
  rw [descendantBulkCoefficient_map] at hcoeff
  obtain ⟨w, hw, hne⟩ :=
    exists_evaluate_ne_zero_of_descendantBulkCoefficient_ne_zero odd b _ hcoeff
  have hA (r : ℕ) : A r ∈ torusBorelDegree Bool (SeidelSpace k F[Y]) ((n + 2 : ℕ) : ℤ) := by
    have hs : (sign^[r]) a₀ ∈ torusBorelDegree Bool F[Y] (n : ℤ) := by
      induction r with
      | zero =>
        rw [← torusBorelGrading_piece]
        exact ha₀
      | succ r ih =>
        rw [Function.iterate_succ_apply']
        exact torusBorelSign_mem_degree Bool F[Y] ih
    rw [← torusBorelGrading_piece] at hs
    rw [Nat.cast_add, Nat.cast_ofNat]
    exact seidelGysinZero_mem_degree k F[Y] hs
  have hB : B ∈ torusBorelDegree Bool (SeidelSpace k F[Y]) ((t + 2 : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_ofNat]
    exact seidelGysinInfinity_mem_degree k F[Y] haInf
  have ht (l : List J) :
      ∃ e : Fin (tail l).length → ℕ,
        (∀ i, (tail l).get i ∈ torusBorelDegree Bool (SeidelSpace k F[Y]) (e i)) ∧
        (∑ i, (e i : ℤ)) = (l.map fun j => (degree j : ℤ)).sum + ((t + 2 : ℕ) : ℤ) := by
    induction l with
    | nil =>
      refine ⟨fun _ => t + 2, ?_, ?_⟩
      · change ∀ i : Fin 1, [B].get i ∈ torusBorelDegree Bool (SeidelSpace k F[Y]) ((t + 2 : ℕ) : ℤ)
        intro i
        rw [Subsingleton.elim i 0]
        exact hB
      · change (∑ _ : Fin 1, ((t + 2 : ℕ) : ℤ)) = _
        simp
    | cons j l ih =>
      obtain ⟨e, he, hs⟩ := ih
      have hu := seidelBulkLift_mem_degree k F[Y] (hbulk j)
      refine ⟨Fin.cons (degree j) e, fun i => Fin.cases hu he i, ?_⟩
      rw [List.map_cons, List.sum_cons, add_assoc, ← hs]
      exact Fin.sum_univ_succ (fun i : Fin ((tail l).length + 1) => ((Fin.cons (degree j) e : _ → ℕ) i : ℤ))
  obtain ⟨e, he, hs⟩ := ht w
  let D : Fin (v w).length → ℕ := Fin.cons (n + 2) e
  have hD : ∀ i, (v w).get i ∈ torusBorelDegree Bool (SeidelSpace k F[Y]) (D i) :=
    fun i => Fin.cases (hA (w.countP odd)) he i
  obtain ⟨ε, hε, hdeg⟩ := E.sectionCorrelator_exists_section_coeff_degree sec (v w) D hD m hne
  refine ⟨ε, hε, ?_⟩
  have hsum : (∑ i, (D i : ℤ)) = ((n + 2 : ℕ) : ℤ) + ∑ i, (e i : ℤ) :=
    Fin.sum_univ_succ (fun i : Fin ((tail w).length + 1) => (D i : ℤ))
  obtain ⟨hwSum, hwLen⟩ := bulkWord_degree_sum degree b hw
  have hlen : (v w).length = w.length + 2 := by simp [v, tail]
  have hb := bulkIndexExponent_degree_sum degree mb
  have hc : (w.length : ℤ) = b.sum (fun _ c => (c : ℤ)) := by
    rw [hwLen, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  rw [hsum, hs, hwSum, hlen, E.dim_eq] at hdeg
  change 2 * b.sum (fun _ c => (c : ℤ)) - b.sum (fun i c => (c : ℤ) * (degree i : ℤ)) = _ at hb
  push_cast at hdeg
  omega

end HodgeAtoms
