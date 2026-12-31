module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573.borel_bulk_completion
public import Mathlib.RingTheory.LaurentSeries
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion.api.functoriality_public.limitProj
public import HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573.loop_polynomials_public.loopDegreePiece
public import Mathlib.CategoryTheory.Action.Basic

@[expose] public noncomputable section

open NNReal

namespace HodgeAtoms.EquivariantLoop

variable (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
  (d : {a : ℕ // 0 < a} → ℕ)
  {M : Type} [AddCommMonoid M] (degM : M →+ ℤ) (energy : M →+ ℝ)
  {ι : Type} (degι : ι → ℤ)



/-- The energy filtration: the `n`th step is spanned by the monomials `Q^m x_i` with
`n ≤ energy m`. -/
def novikovEnergyFiltration (ι : Type) (n : ℕ) : Submodule ℂ (FormalLoop.LoopPolynomials (borelBulkCompletion Y d) M ι) :=
  Finsupp.supported (ι →₀ borelBulkCompletion Y d) ℂ {m : M | (n : ℝ) ≤ energy m}

/-- The energy filtration is descending. -/
theorem novikovEnergyFiltration_antitone :
    Antitone (novikovEnergyFiltration Y d energy ι) := by
  intro a b h
  exact Finsupp.supported_mono fun m hm =>
    le_trans ((Nat.cast_le (α := ℝ)).2 h) hm

/-- The graded `Q`-adic completion of the module with monomials `Q^m x_i` and coefficients in
`H_T^*(Y; ℂ)[[b]]`: the direct sum over total degrees of the inverse limits of the homogeneous
pieces modulo the energy filtration. -/
@[blueprint "graded_novikov_completion"]
def gradedNovikovCompletion : ModuleCat.{0} ℂ :=
  NativeFilteredGradedModuleCompletion.completion (FormalLoop.loopDegreePiece (NativeFilteredGradedModuleCompletion.piece (borelBulkDegreePiece Y d) (borelBulkFiltration Y d) (borelBulkFiltration_antitone Y d)) degM degι)
    (novikovEnergyFiltration Y d energy ι) (novikovEnergyFiltration_antitone Y d energy)

/-- The uncompleted Laurent Novikov module: finitely supported functions
Γ →₀ LaurentSeries A, i.e. the direct sum over Γ of copies of A((t)),
t = z⁻¹. Each Laurent coefficient has exponent support bounded below in t. -/
abbrev LaurentNovikovModule (Γ : Type) [AddCommMonoid Γ] (A : Type) [AddCommGroup A]
    [Module ℂ A] : Type :=
  Γ →₀ LaurentSeries A

/-- The total-degree-`w` part of the Laurent Novikov module. -/
def laurentNovikovDegreePiece (w : ℤ) :
    Submodule ℂ (LaurentNovikovModule M (borelBulkCompletion Y d)) :=
  Finsupp.submodule fun m => ⨅ n : ℤ,
    (NativeFilteredGradedModuleCompletion.piece
      (borelBulkDegreePiece Y d) (borelBulkFiltration Y d)
      (borelBulkFiltration_antitone Y d) (w - degM m + 2 * n)).comap
        (HahnSeries.coeff.linearMap n)

/-- Membership in the total-degree-`w` part of the Laurent Novikov module, coefficient by
coefficient. -/
theorem mem_laurentNovikovDegreePiece_iff {w : ℤ} {f : LaurentNovikovModule M (borelBulkCompletion Y d)} :
    f ∈ laurentNovikovDegreePiece Y d degM w ↔ ∀ (m : M) (n : ℤ), (f m).coeff n ∈
      NativeFilteredGradedModuleCompletion.piece
        (borelBulkDegreePiece Y d) (borelBulkFiltration Y d)
        (borelBulkFiltration_antitone Y d) (w - degM m + 2 * n) := by
  simp [laurentNovikovDegreePiece]

/-- The energy-`n` submodule of the uncompleted Laurent Novikov module
`LaurentNovikovModule M (borelBulkCompletion Y d)` (finitely supported sums indexed by `M`, one Laurent series
over `borelBulkCompletion Y d` at each class): the sums whose Laurent coefficient at `m`
vanishes whenever `energy m < (n : ℝ)`. -/
def laurentNovikovEnergyFiltration (n : ℕ) :
    Submodule ℂ (LaurentNovikovModule M (borelBulkCompletion Y d)) :=
  Finsupp.supported (LaurentSeries (borelBulkCompletion Y d)) ℂ
    {m : M | (n : ℝ) ≤ energy m}

/-- The Laurent Novikov energy filtration is descending. -/
theorem laurentNovikovEnergyFiltration_antitone :
    Antitone (laurentNovikovEnergyFiltration Y d energy) := by
  intro a b h
  exact Finsupp.supported_mono fun m hm =>
    le_trans ((Nat.cast_le (α := ℝ)).2 h) hm

/-- The graded completed Laurent loop module `H_T^*(Y)((z⁻¹))[[Q]]`: each homogeneous Novikov
coefficient is a Laurent series in `x = z⁻¹`, and the outer direct sum has finitely many total
homogeneous parts. -/
@[blueprint "graded_laurent_novikov_completion"]
abbrev gradedLaurentNovikovCompletion : ModuleCat.{0} ℂ :=
  NativeFilteredGradedModuleCompletion.completion (laurentNovikovDegreePiece Y d degM)
    (laurentNovikovEnergyFiltration Y d energy)
    (laurentNovikovEnergyFiltration_antitone Y d energy)

/-- The strictly negative Laurent Novikov module: finitely supported functions
M →₀ HahnSeries ℕ A; term n stands for z^-(n+1) = t^(n+1) with t = z⁻¹. -/
abbrev NegativeLaurentNovikovModule (M : Type) [AddCommMonoid M] (A : Type)
    [AddCommGroup A] [Module ℂ A] : Type :=
  M →₀ HahnSeries ℕ A

/-- The total-degree-`w` part of the negative Laurent Novikov module. -/
def negativeLaurentNovikovDegreePiece (w : ℤ) :
    Submodule ℂ (NegativeLaurentNovikovModule M (borelBulkCompletion Y d)) where
  carrier := {f | ∀ (m : M) (n : ℕ),
    (f m).coeff n ∈ NativeFilteredGradedModuleCompletion.piece
      (borelBulkDegreePiece Y d) (borelBulkFiltration Y d)
      (borelBulkFiltration_antitone Y d) (w - degM m + 2 * (n : ℤ) + 2)}
  zero_mem' := fun _ _ => Submodule.zero_mem _
  add_mem' := by
    intro f g hf hg m n
    rw [Finsupp.add_apply, HahnSeries.coeff_add]
    exact Submodule.add_mem _ (hf m n) (hg m n)
  smul_mem' := by
    intro c f hf m n
    rw [Finsupp.smul_apply, HahnSeries.coeff_smul]
    exact Submodule.smul_mem _ c (hf m n)

/-- The energy filtration on negative Laurent Novikov coefficients. -/
def negativeLaurentNovikovEnergyFiltration (n : ℕ) :
    Submodule ℂ (NegativeLaurentNovikovModule M (borelBulkCompletion Y d)) :=
  Finsupp.supported (HahnSeries ℕ (borelBulkCompletion Y d)) ℂ
    {m : M | (n : ℝ) ≤ energy m}

/-- The negative-half energy filtration is descending. -/
theorem negativeLaurentNovikovEnergyFiltration_antitone :
    Antitone (negativeLaurentNovikovEnergyFiltration Y d energy) := by
  intro a b h
  exact Finsupp.supported_mono fun m hm =>
    le_trans ((Nat.cast_le (α := ℝ)).2 h) hm

/-- The graded `Q`-adic completion of `z⁻¹ H_T^*(Y)[[z⁻¹]]`. -/
@[blueprint "graded_negative_laurent_novikov_completion"]
abbrev gradedNegativeLaurentNovikovCompletion : ModuleCat.{0} ℂ :=
  NativeFilteredGradedModuleCompletion.completion
    (negativeLaurentNovikovDegreePiece Y d degM)
    (negativeLaurentNovikovEnergyFiltration Y d energy)
    (negativeLaurentNovikovEnergyFiltration_antitone Y d energy)

end HodgeAtoms.EquivariantLoop
