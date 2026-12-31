module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.isSeidelCorrespondence.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.bulk_sum_single
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.smul_left.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion.api

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "BulkIndex[" d "]" => (({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
  Finset {a : {n : ℕ // 0 < n} // Odd (d a)})

variable {k : ℤ} {Y : SmoothProjectiveComplexVariety} [ModObj (T).X Y.over]
  [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]

set_option quotPrecheck false

local notation "M" => ↥(projectiveEffectiveCurveHomology Y.over)
local notation "A" => ComplexPoint Y.over
local notation "V" => SeidelFibreCohomology 0 A
local notation "W" => SeidelFibreCohomology k A

/-- Reading a single input coefficient of an additive Seidel correspondence gives
representability and additivity of the section coefficient, also at differences of
effective classes. -/
theorem IsSeidelCorrespondence.coefficient_rep_add
    (action : IsRankOneTorusAction Y)
    (E : SeidelVariety k Y) (d : {a : ℕ // 0 < a} → ℕ)
    (e : {a : ℕ // 0 < a} → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (degM : ↥(projectiveEffectiveCurveHomology Y.over) →+ ℤ)
    (wt : ↥(projectiveEffectiveCurveHomology Y.over) →+ ℝ) (hwt : ∀ m, 0 ≤ wt m)
    (ordinary : ↥(projectiveEffectiveCurveHomology Y.over) →+
      EquivariantNumericalCurveGroup Y.over)
    (hordinary : ordinary = ordinaryEquivariantCurveClass Y.over)
    (β : EquivariantNumericalCurveGroup Y.over)
    (βbar : EquivariantNumericalCurveGroup Y.over →+ ℤ)
    (hβbar : ∀ b, ((βbar b : ℤ) : ℂ) = equivariantWeightOnePairing Y.over b)
    (hk : k = -βbar β)
    (F : seidelFibreCompletion 0 (ComplexPoint Y.over)
          ↥(projectiveEffectiveCurveHomology Y.over) degM wt d →+
        seidelFibreLocalization k (ComplexPoint Y.over)
          ↥(projectiveEffectiveCurveHomology Y.over) degM wt d hwt)
    (h : IsSeidelCorrespondence action E d e degM wt hwt ordinary hordinary β βbar hβbar hk F)
    (p n : M) (mb : BulkIndex[d]) :
    let C := seidelSectionCoefficient E e (fun a => decide (d a % 2 = 1))
      (-β + ordinary p - ordinary n) (bulkIndexExponent mb)
    (∀ v : V, ∃ w : W, ∀ a, seidelFibrePairing k Y action w a = C v a) ∧
      ∀ (v w : V) a, C (v + w) a = C v a + C w a := by
  classical
  intro C
  let X := seidelFibreCompletion 0 A M degM wt d
  let Z := gradedNovikovBulkCompletion ℂ W (seidelFibreGrading k A) M degM wt d
  let := gradedNovikovBulkModule ℂ W (seidelFibreGrading k A) M degM wt d hwt
  let i := seidelFibreToLocalization k A M degM wt hwt d
  let u := gradedNovikovBulkCoeff ℂ V (seidelFibreGrading 0 A) M degM wt d
  let l (δ : M) := gradedNovikovBulkCoeff ℂ W (seidelFibreGrading k A) M degM wt d
    (p + δ) mb
  let oneAt (δ : M) := AddMonoidAlgebra.single δ (1 : ℂ)
  let supported (x : X) := ∀ t m, (t ≠ n ∨ m ≠ (0, ∅)) → u t m x = 0
  have single (v : V) : ∃ x : X, supported x ∧ u n (0, ∅) x = v :=
    gradedNovikovBulkCompletion_exists_single ℂ V (seidelFibreGrading 0 A) M degM wt d
      n (0, ∅) v
  have rep (x : X) : ∃ (δ : M) (y : Z), oneAt δ • F x = i y :=
    IsSeidelCorrespondence.rep action E d e degM wt hwt ordinary hordinary β βbar hβbar hk F h x
  have readCoeff (x : X) (hx : supported x) (δ : M) (y : Z)
      (hy : oneAt δ • F x = i y) (a : W) :
      seidelFibrePairing k Y action (l δ y) a = C (u n (0, ∅) x) a := by
    refine (IsSeidelCorrespondence.pairing action E d e degM wt hwt ordinary hordinary
      β βbar hβbar hk F h x δ y hy (p + δ) mb a).trans ?_
    let D (t : M) (m : {j : ℕ // 0 < j} →₀ ℕ) (v : V) :=
      seidelSectionCoefficient E e (fun j => decide (d j % 2 = 1))
        (-β + ordinary (p + δ) - ordinary δ - ordinary t) m v a
    have hz (t m) : D t m 0 = 0 := by
      let := seidelFibreAction 0 A
      let := seidelFibreAction_continuousSMul 0 A
      have hzero := seidelSectionCoefficient_smul_left E e (fun j => decide (d j % 2 = 1))
        (-β + ordinary (p + δ) - ordinary δ - ordinary t) m 0 a 0
      rw [mul_zero, zero_mul] at hzero
      exact hzero
    refine (seidelBulkSum_single d n mb (fun t m => u t m x) D hx hz).trans ?_
    dsimp only [D, C]
    rw [map_add, ← add_assoc, add_sub_cancel_right]
  constructor
  · intro v
    obtain ⟨x, hx, rfl⟩ := single v
    obtain ⟨δ, y, hy⟩ := rep x
    exact ⟨l δ y, readCoeff x hx δ y hy⟩
  · intro v w a
    obtain ⟨x, hx, rfl⟩ := single v
    obtain ⟨x', hx', rfl⟩ := single w
    obtain ⟨δ, y, hy⟩ := rep x
    obtain ⟨δ', y', hy'⟩ := rep x'
    have mul (s t : M) : oneAt s * oneAt t = oneAt (s + t) := by
      dsimp only [oneAt]
      rw [AddMonoidAlgebra.single_mul_single, mul_one]
    have lin (s : M) (z : Z) : i (oneAt s • z) = oneAt s • i z :=
      seidelFibreToLocalization_single k A M degM wt hwt d s z
    have h1 : oneAt (δ + δ') • F x = i (oneAt δ' • y) := by
      rw [lin, ← hy, ← mul_smul, mul, add_comm δ' δ]
    have h2 : oneAt (δ + δ') • F x' = i (oneAt δ • y') := by
      rw [lin, ← hy', ← mul_smul, mul]
    have h12 : oneAt (δ + δ') • F (x + x') = i (oneAt δ' • y + oneAt δ • y') := by
      rw [map_add, smul_add, h1, h2]
      exact (i.map_add (oneAt δ' • y) (oneAt δ • y')).symm
    have uadd (t m) : u t m (x + x') = u t m x + u t m x' :=
      (u t m).map_add x x'
    have hxx : supported (x + x') := by
      intro t m ht
      rw [uadd, hx t m ht, hx' t m ht, zero_add]
    have hsum := readCoeff (x + x') hxx _ _ h12 a
    rw [map_add, map_add, LinearMap.add_apply, readCoeff x hx _ _ h1 a,
      readCoeff x' hx' _ _ h2 a, uadd] at hsum
    exact hsum.symm

end HodgeAtoms
