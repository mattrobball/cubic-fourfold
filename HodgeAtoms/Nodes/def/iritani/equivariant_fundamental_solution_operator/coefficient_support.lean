module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_operator
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_operator.kernel
import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.action.coefficient.basic.api
import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.convolution_equiv
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.k0_identity
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.api

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped BigOperators MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

local notation "F[" Y "]" => ComplexPoint (SmoothProjectiveComplexVariety.over Y)
local notation "D[" Y "]" => effectiveNumericalCurveClasses (SmoothProjectiveComplexVariety.structureMap Y)
local notation "L[" Y "]" => LocalizedBorelLoopCohomology F[Y] ℂ
local notation "Index" => {a : ℕ // 0 < a}
local notation "Energy[" Y ", " ω "]" =>
  (ampleCurveEnergy (SmoothProjectiveComplexVariety.structureMap Y) ω).comp
    (D[Y]).subtype
local notation "Grading[" Y "]" =>
  (⟨localizedBorelLoopDegree F[Y] ℂ, localizedBorelLoopDegree_isInternal F[Y] ℂ⟩ :
    TauCeti.InternalGrading ℂ L[Y] ℤ)
local notation "C[" Y ", " ω ", " degree "]" =>
  gradedNovikovBulkCompletion ℂ L[Y] Grading[Y] D[Y] (novikovCurveDegree Y) Energy[Y, ω] degree
local notation "BulkMonomial[" degree "]" =>
  (({a : Index // Even (degree a)} →₀ ℕ) × Finset {a : Index // Odd (degree a)})
local notation "coeff[" Y ", " ω ", " degree "]" =>
  gradedNovikovBulkCoeff ℂ L[Y] Grading[Y] D[Y] (novikovCurveDegree Y) Energy[Y, ω] degree

private theorem smul_localized_zero (Y : SmoothProjectiveComplexVariety)
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)] (z : ℤ) :
    z • (0 : L[Y]) = 0 := by
  have h : ∀ (M : Type) [AddCommGroup M] (z : ℤ), z • (0 : M) = 0 := fun M _ z => smul_zero z
  first
  | exact smul_zero z
  | exact h L[Y] z
  | exact TensorProduct.smul_zero z

variable (Y : SmoothProjectiveComplexVariety)
  [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
  (action : letI : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ (T).X) (ComplexPoint Y.over) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))))
    ∀ (g : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ (T).X) (x : ComplexPoint Y.over),
      (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
        (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x)
  (ω : AmpleRealDivisorClass Y.scheme)
  (degree : Index → ℕ) (bulk : Index → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
  (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0)

open scoped Classical in
/-- If all coefficients of `f` strictly below a curve class and a bulk monomial vanish, then the
fundamental solution does not change the coefficient of `f` there. -/
theorem equivariantFundamentalSolutionOperator_coeff_eq_self (f : C[Y, ω, degree]) (q : D[Y])
    (mb : BulkMonomial[degree])
    (hf : ∀ (e₁ e₂ : D[Y]) (p₁ p₂ : {a : Index // Even (degree a)} →₀ ℕ)
      (s : Finset {a : Index // Odd (degree a)}), e₁ + e₂ = q → p₁ + p₂ = mb.1 → s ⊆ mb.2 →
        (e₁ ≠ 0 ∨ p₁ ≠ 0 ∨ s ≠ ∅) → coeff[Y, ω, degree] e₂ (p₂, mb.2 \ s) f = 0) :
    coeff[Y, ω, degree] q mb (equivariantFundamentalSolutionOperator Y action ω degree bulk hbulk f) =
      coeff[Y, ω, degree] q mb f := by
  letI := effectiveCurveAntidiagonal Y.structureMap ω
  rw [equivariantFundamentalSolutionOperator_coeff]
  have hzero : ∀ e ∈ Finset.antidiagonal q, ∀ p ∈ Finset.antidiagonal mb.1, ∀ s ∈ mb.2.powerset,
      (e.1 ≠ 0 ∨ p.1 ≠ 0 ∨ s ≠ ∅) →
      oddMonomialSign degree (mb.2 \ s) s •
        equivariantFundamentalSolutionCoefficient Y action degree bulk hbulk e.1
          (bulkIndexExponent (d := degree) (p.1, s))
          (coeff[Y, ω, degree] e.2 (p.2, mb.2 \ s) f) = 0 := by
    intro e he p hp s hs hne
    rw [hf e.1 e.2 p.1 p.2 s (Finset.mem_antidiagonal.mp he) (Finset.mem_antidiagonal.mp hp)
      (Finset.mem_powerset.mp hs) hne, map_zero]
    exact smul_localized_zero Y _
  have hq : (0, q) ∈ Finset.antidiagonal q := Finset.mem_antidiagonal.mpr (zero_add q)
  have hp : (0, mb.1) ∈ Finset.antidiagonal mb.1 := Finset.mem_antidiagonal.mpr (zero_add mb.1)
  have hs : ∅ ∈ mb.2.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
  refine (Finset.sum_eq_single_of_mem _ hq fun e he hne => Finset.sum_eq_zero fun p hp =>
    Finset.sum_eq_zero fun s hs => hzero e he p hp s hs (Or.inl fun h => hne ?_)).trans ?_
  · have h2 := Finset.mem_antidiagonal.mp he
    rw [h, zero_add] at h2
    exact Prod.ext h h2
  refine (Finset.sum_eq_single_of_mem _ hp fun p hp hne => Finset.sum_eq_zero fun s hs =>
    hzero _ hq p hp s hs (Or.inr (Or.inl fun h => hne ?_))).trans ?_
  · have h2 := Finset.mem_antidiagonal.mp hp
    rw [h, zero_add] at h2
    exact Prod.ext h h2
  refine (Finset.sum_eq_single_of_mem _ hs fun s hs hne =>
    hzero _ hq _ hp s hs (Or.inr (Or.inr hne))).trans ?_
  dsimp only
  rw [Finset.sdiff_empty, oddMonomialSign_empty_right, one_zsmul, bulkIndexExponent_zero,
    equivariantFundamentalSolutionCoefficient_zero_apply]

/-- The fundamental solution is triangular: if its values on `f` have no coefficients in a set of
curve classes closed under passing to a summand, then neither has `f`. -/
theorem equivariantFundamentalSolutionOperator_coeff_eq_zero_of_apply (f : C[Y, ω, degree])
    (A : D[Y] → Prop) (hA : ∀ e₁ e₂, A (e₁ + e₂) → A e₂)
    (hf : ∀ q (mb : BulkMonomial[degree]), A q → coeff[Y, ω, degree] q mb
      (equivariantFundamentalSolutionOperator Y action ω degree bulk hbulk f) = 0)
    (q : D[Y]) (mb : BulkMonomial[degree]) (hq : A q) :
    coeff[Y, ω, degree] q mb f = 0 := by
  classical
  letI := effectiveCurveAntidiagonal Y.structureMap ω
  obtain ⟨n, hn⟩ : ∃ n, (Finset.antidiagonal q).card +
      gradedNovikovBulkMonomialSize degree mb = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing q mb with
  | _ n ih =>
    rw [← equivariantFundamentalSolutionOperator_coeff_eq_self Y action ω degree bulk hbulk f q mb]
    · exact hf q mb hq
    intro e₁ e₂ p₁ p₂ s he hp hs hne
    refine ih _ ?_ e₂ (p₂, mb.2 \ s) (hA e₁ e₂ (he.symm ▸ hq)) rfl
    rw [← hn]
    exact gradedNovikovBulkMeasure_lt Energy[Y, ω] degree (effectiveCurveEnergy_nonneg Y ω)
      (effectiveCurveEnergy_pos Y ω) (fun a b c h => add_right_cancel h) (e := (e₁, e₂))
      (p := (p₁, p₂)) (Finset.mem_antidiagonal.mpr he) (Finset.mem_antidiagonal.mpr hp)
      (Finset.mem_powerset.mpr hs) hne

/-- On a series supported at the zero curve class and the trivial bulk monomial the fundamental
solution acts by its kernel. -/
theorem equivariantFundamentalSolutionOperator_coeff_of_constant (f : C[Y, ω, degree])
    (hf : ∀ q (mb : BulkMonomial[degree]), (q ≠ 0 ∨ mb ≠ (0, ∅)) → coeff[Y, ω, degree] q mb f = 0)
    (q : D[Y]) (mb : BulkMonomial[degree]) :
    coeff[Y, ω, degree] q mb (equivariantFundamentalSolutionOperator Y action ω degree bulk hbulk f) =
      equivariantFundamentalSolutionCoefficient Y action degree bulk hbulk q
        (bulkIndexExponent (d := degree) mb) (coeff[Y, ω, degree] 0 (0, ∅) f) := by
  classical
  letI := effectiveCurveAntidiagonal Y.structureMap ω
  rw [equivariantFundamentalSolutionOperator_coeff]
  have hzero : ∀ e₁ e₂ p₁ p₂ (s : Finset {a : Index // Odd (degree a)}),
      (e₂ ≠ 0 ∨ p₂ ≠ 0 ∨ mb.2 \ s ≠ ∅) →
      oddMonomialSign degree (mb.2 \ s) s •
        equivariantFundamentalSolutionCoefficient Y action degree bulk hbulk e₁
          (bulkIndexExponent (d := degree) (p₁, s))
          (coeff[Y, ω, degree] e₂ (p₂, mb.2 \ s) f) = 0 := by
    intro e₁ e₂ p₁ p₂ s hne
    rw [hf e₂ (p₂, mb.2 \ s), map_zero]
    · exact smul_localized_zero Y _
    rcases hne with h | h | h
    · exact Or.inl h
    · exact Or.inr fun h' => h (congrArg Prod.fst h')
    · exact Or.inr fun h' => h (congrArg Prod.snd h')
  have hq : (q, 0) ∈ Finset.antidiagonal q := Finset.mem_antidiagonal.mpr (add_zero q)
  have hp : (mb.1, 0) ∈ Finset.antidiagonal mb.1 := Finset.mem_antidiagonal.mpr (add_zero mb.1)
  have hs : mb.2 ∈ mb.2.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl _)
  refine (Finset.sum_eq_single_of_mem _ hq fun e he hne => Finset.sum_eq_zero fun p hp =>
    Finset.sum_eq_zero fun s hs => hzero e.1 e.2 p.1 p.2 s (Or.inl fun h => hne ?_)).trans ?_
  · have h2 := Finset.mem_antidiagonal.mp he
    rw [h, add_zero] at h2
    exact Prod.ext h2 h
  refine (Finset.sum_eq_single_of_mem _ hp fun p hp hne => Finset.sum_eq_zero fun s hs =>
    hzero _ _ p.1 p.2 s (Or.inr (Or.inl fun h => hne ?_))).trans ?_
  · have h2 := Finset.mem_antidiagonal.mp hp
    rw [h, add_zero] at h2
    exact Prod.ext h2 h
  refine (Finset.sum_eq_single_of_mem _ hs fun s hs hne =>
    hzero _ _ _ _ s (Or.inr (Or.inr fun h => hne (Finset.Subset.antisymm
      (Finset.mem_powerset.mp hs) (Finset.sdiff_eq_empty_iff_subset.mp h))))).trans ?_
  dsimp only
  have hsign : oddMonomialSign degree ∅ mb.2 = 1 := by
    rw [oddMonomialSign_def]
    have hind : Finsupp.indicator (∅ : Finset {a : Index // Odd (degree a)})
        (fun _ _ => (1 : ℕ)) = 0 := by
      ext a
      simp [Finsupp.indicator]
    rw [hind]
    simp
  rw [Finset.sdiff_self, hsign, one_zsmul]

end HodgeAtoms
