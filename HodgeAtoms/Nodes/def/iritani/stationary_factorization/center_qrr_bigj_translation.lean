module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopStagePositive
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopTransition
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopStageDegree
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration_public.polyVar
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration_public.polyVar.api
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration_public.filtration
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration_public.filtrationGenerators
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_grading_public.polyGrading
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function.transition.api
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopStageDegree.api
import HodgeAtoms.Nodes.Concepts.NonnegativeZCoefficientSubring.api
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.Finset.Sort

public noncomputable section

open scoped DirectSum TensorProduct


namespace HodgeAtoms

open HodgeAtoms.QRR

section

variable {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J]
  (ω : Γ → ℝ) (degΓ : Γ →+ ℤ)
  {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
  (b : J → ⨁ i, V i) (deg_b : J → ℕ)
  (hb : ∀ i, b i ∈ DirectSum.summand ℂ V (deg_b i))
variable (U : Finset (J ×ₗ (ℕ ×ₗ ℤ)))

/-- The basis index of a bulk coordinate of `BulkCoord = J ×ₗ (ℕ ×ₗ ℤ)`. -/
def bulkCls (u : J ×ₗ (ℕ ×ₗ ℤ)) : J := (ofLex u).1

/-- The `z`-power of a bulk coordinate of `BulkCoord = J ×ₗ (ℕ ×ₗ ℤ)`. -/
def bulkPow (u : J ×ₗ (ℕ ×ₗ ℤ)) : ℕ := (ofLex (ofLex u).2).1

/-- The `λ`-exponent of a bulk coordinate of `BulkCoord = J ×ₗ (ℕ ×ₗ ℤ)`. -/
def bulkLam (u : J ×ₗ (ℕ ×ₗ ℤ)) : ℤ := (ofLex (ofLex u).2).2

/-- The homogeneous weight of a bulk coordinate: the loop-module degree of the tautological
input term `z^{pow u} x_u ⊗ φ_{cls u}` is `weight u + 2 * pow u + deg_b (cls u) = 2`. -/
def bulkWeight (deg_b : J → ℕ) (u : J ×ₗ (ℕ ×ₗ ℤ)) : ℤ :=
  2 - (deg_b (bulkCls u) : ℤ) - 2 * (bulkPow u : ℤ)

/-- The position of a coordinate in `U`: strictly monotone on `U`. -/
def bulkPos {U : Finset (J ×ₗ (ℕ ×ₗ ℤ))} (u : ↥U) : ℕ := (U.orderIsoOfFin rfl).symm u |>.val

theorem bulkPos_strictMono {U : Finset (J ×ₗ (ℕ ×ₗ ℤ))} :
    StrictMono (fun u : ↥U => bulkPos u) := by
  intro a b hab
  show bulkPos a < bulkPos b
  have h := (U.orderIsoOfFin rfl).symm.strictMono hab
  rw [Fin.lt_def] at h
  exact h

/-- The homogeneous weight of a coordinate of `U`, as a function on `U`. -/
def bulkWeightOfFinset (deg_b : J → ℕ) (U : Finset (J ×ₗ (ℕ ×ₗ ℤ))) : ↥U → ℤ :=
  fun u => bulkWeight deg_b u.1

/-- The tautological bulk input for a finite set of coordinates: at each stage, the sum over
the coordinates `u ∈ U` of `z^{pow u} x_u ⊗ φ_{cls u}`, where `x_u` is the formal variable of
the QRR coefficient ring and `φ` is a family of classes in graded cohomology. -/
def centerQrrFinsetInputStage (n : ℕ) :
    LoopStage ω
      (bulkWeightOfFinset deg_b U) (bulkPos (U := U))
      (⨁ i, V i) n :=
  ∑ u : ↥U,
    (HahnSeries.single ((bulkPow u.1 : ℕ) : ℤ)
      (Ideal.Quotient.mk
        (filtration ω
          (bulkWeightOfFinset deg_b U) (bulkPos (U := U)) n)
        (polyVar Γ (bulkWeightOfFinset deg_b U) u))) ⊗ₜ[ℂ]
      b (bulkCls u.1)


/-- The expanded form of the tautological bulk input: each variable contributes one Laurent term. -/
theorem centerQrrFinsetInputStage_def (n : ℕ) :
    centerQrrFinsetInputStage ω b deg_b U n =
      ∑ u : ↥U,
        (HahnSeries.single ((bulkPow u.1 : ℕ) : ℤ)
          (Ideal.Quotient.mk
            (filtration ω
              (bulkWeightOfFinset deg_b U) (bulkPos (U := U)) n)
            (polyVar Γ (bulkWeightOfFinset deg_b U) u))) ⊗ₜ[ℂ]
          b (bulkCls u.1) := by
  rfl

omit [LinearOrder J] in
/-- The expanded homogeneous weight of a coordinate of `U`. -/
theorem bulkWeightOfFinset_apply (u : ↥U) :
    bulkWeightOfFinset deg_b U u =
      2 - (deg_b (bulkCls u.1) : ℤ) - 2 * (bulkPow u.1 : ℤ) := by
  rfl

/-- Every generating variable lies in the zeroth stage ideal. -/
theorem polyVar_mem_filtration_zero (j : ↥U) :
    polyVar Γ (bulkWeightOfFinset deg_b U) j ∈
      filtration ω
        (bulkWeightOfFinset deg_b U) (bulkPos (U := U)) 0 := by
  have hmem :
      polyVar Γ (bulkWeightOfFinset deg_b U) j ∈
        filtrationGenerators ω
          (bulkWeightOfFinset deg_b U) (bulkPos (U := U)) (0 + 1) := by
    rcases Nat.eq_zero_or_pos (bulkPos j) with h | h
    · refine Or.inr (Or.inr (Or.inl ⟨[j], ?_, ?_, ?_⟩))
      · show 0 + 1 ≤ [j].length
        simp
      · intro x hx
        rw [List.mem_singleton] at hx
        rw [hx] at ⊢
        omega
      · simp only [List.map_singleton, List.prod_singleton]
    · exact Or.inr (Or.inr (Or.inr ⟨j, by omega, rfl⟩))
  rw [filtration, TwoSidedIdeal.mem_asIdeal]
  exact SetLike.mem_coe.mp (TwoSidedIdeal.subset_span hmem)

/-- The tautological bulk input vanishes at the zeroth stage. -/
theorem centerQrrFinsetInputStage_zero :
    centerQrrFinsetInputStage ω b deg_b U 0 = 0 := by
  rw [centerQrrFinsetInputStage_def]
  refine Finset.sum_eq_zero fun u _ => ?_
  have hmem := polyVar_mem_filtration_zero ω deg_b U u
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
  exact TensorProduct.zero_tmul _ _


/-- The stages of the tautological bulk input are compatible with the transition maps of the
loop module. -/
theorem centerQrrFinsetInputStage_loopTransition (n : ℕ) :
    loopTransition ω
        (bulkWeightOfFinset deg_b U) (bulkPos (U := U)) (⨁ i, V i) n
        (centerQrrFinsetInputStage ω b deg_b U (n + 1)) =
      centerQrrFinsetInputStage ω b deg_b U n := by
  rw [centerQrrFinsetInputStage_def, centerQrrFinsetInputStage_def, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [loopTransition_single_tmul, stageTransition_mk]


/-- Each stage of the tautological bulk input has no negative powers of `z`. -/
theorem centerQrrFinsetInputStage_mem_loopStagePositive (n : ℕ) :
    centerQrrFinsetInputStage ω b deg_b U n ∈
      loopStagePositive ω
        (bulkWeightOfFinset deg_b U) (bulkPos (U := U)) (⨁ i, V i) n := by
  rw [centerQrrFinsetInputStage_def]
  refine Submodule.sum_mem _ fun u _ => ?_
  apply Submodule.subset_span
  refine ⟨b (bulkCls u.1), HahnSeries.single ((bulkPow u.1 : ℕ) : ℤ)
    (Ideal.Quotient.mk
      (filtration ω
        (bulkWeightOfFinset deg_b U) (bulkPos (U := U)) n)
      (polyVar Γ (bulkWeightOfFinset deg_b U) u)),
    ?_, rfl⟩
  rw [Nodes.Concepts.mem_nonnegativeZCoefficientSubring_iff]
  intro k hk
  exact HahnSeries.coeff_single_of_ne (by omega)


include hb in
/-- Each stage of the tautological bulk input is homogeneous of degree `2`. -/
theorem centerQrrFinsetInputStage_mem_loopStageDegree (n : ℕ) :
    centerQrrFinsetInputStage ω b deg_b U n ∈
      loopStageDegree degΓ ω
        (bulkWeightOfFinset deg_b U) (bulkPos (U := U))
        V n 2 := by
  rw [loopStageDegree_eq_span, centerQrrFinsetInputStage_def]
  refine Submodule.sum_mem _ fun u _ => ?_
  apply Submodule.subset_span
  refine ⟨deg_b (bulkCls u.1), b (bulkCls u.1),
    HahnSeries.single ((bulkPow u.1 : ℕ) : ℤ)
      (Ideal.Quotient.mk
        (filtration ω
          (bulkWeightOfFinset deg_b U) (bulkPos (U := U)) n)
        (polyVar Γ (bulkWeightOfFinset deg_b U) u)),
    ?_, ?_, rfl⟩
  · exact hb (bulkCls u.1)
  · intro k
    by_cases hk : k = ((bulkPow u.1 : ℕ) : ℤ)
    · subst hk
      rw [HahnSeries.coeff_single_same, TauCeti.GradedAlgebra.quotientPiece_def]
      have hmem := polyVar_mem (bulkWeightOfFinset deg_b U) degΓ u
      change polyVar Γ (bulkWeightOfFinset deg_b U) u ∈ (polyGrading degΓ (bulkWeightOfFinset deg_b U)).piece (2 - (deg_b (bulkCls u.1) : ℤ) - 2 * (bulkPow u.1 : ℤ)) at hmem
      exact ⟨polyVar Γ (bulkWeightOfFinset deg_b U) u, hmem, rfl⟩
    · rw [HahnSeries.coeff_single_of_ne hk]
      exact zero_mem _

end

end HodgeAtoms
