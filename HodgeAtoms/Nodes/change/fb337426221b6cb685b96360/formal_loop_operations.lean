module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion.api.functoriality_public.limitProj
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.formal_loop_module_public.formalLoopModule

public noncomputable section

open CategoryTheory
open scoped DirectSum

namespace HodgeAtoms.FormalLoop

open NativeFilteredGradedModuleCompletion

variable {𝕜 : Type} [CommRing 𝕜] {C : Type} [AddCommGroup C] [Module 𝕜 C]
  (G : ℤ → Submodule 𝕜 C) (F : ℕ → Submodule 𝕜 C) (hF : Antitone F)
  {M : Type} [AddCommMonoid M] (degM : M →+ ℤ) (energy : M →+ ℝ)

section Coefficient

variable {ι : Type} (degι : ι → ℤ) (level : ι → ℕ) {A : Type} [AddCommGroup A] [Module 𝕜 A]

/-- Apply a linear functional that vanishes on a step of the coefficient filtration to the
coefficient of `Q^m x_i` of an element of the formal loop module, in each total degree at a
truncation in which the monomial survives. -/
@[blueprint "formal_loop_coefficient"]
def loopCoefficient (f : C →ₗ[𝕜] A) (N₀ : ℕ) (hf : ∀ n, N₀ ≤ n → ∀ x ∈ F n, f x = 0)
    (m : M) (i : ι) : formalLoopModule G F hF degM energy degι level →ₗ[𝕜] A :=
  let N := max (⌊energy m⌋₊ + 1) (max (level i + 1) N₀)
  (DirectSum.toModule 𝕜 ℤ _ fun w =>
    (Submodule.liftQ _
      ((f ∘ₗ Finsupp.lapply i ∘ₗ
        (Finsupp.lapply m : LoopPolynomials C M ι →ₗ[𝕜] (ι →₀ C))) ∘ₗ
        (loopDegreePiece G degM degι w).subtype)
      (by
        intro x hx
        refine LinearMap.mem_ker.2 (hf N ((le_max_right _ _).trans (le_max_right _ _)) _
          (hx m i ?_ ?_))
        · refine (Nat.lt_floor_add_one (energy m)).trans_le ?_
          exact_mod_cast le_max_left (⌊energy m⌋₊ + 1) _
        · exact (Nat.lt_succ_self _).trans_le ((le_max_left _ _).trans (le_max_right _ _)))) ∘ₗ
    limitProj (loopDegreePiece G degM degι) (loopFiltration F energy level)
      (loopFiltration_antitone F hF energy level) w N) ∘ₗ
  (equiv (loopDegreePiece G degM degι) (loopFiltration F energy level)
    (loopFiltration_antitone F hF energy level)).toLinearMap

end Coefficient

variable (level : ℤ → ℕ)

/-- The projection of loops polynomial in `Q` and `z^(±1)` to the nonnegative powers of `z`. -/
def polynomialPositivePart : LoopPolynomials C M ℤ →ₗ[𝕜] LoopPolynomials C M ℤ :=
  Finsupp.mapRange.linearMap
    { toFun := fun f => f.filter fun k => 0 ≤ k
      map_add' := fun _ _ => Finsupp.filter_add
      map_smul' := fun _ _ => Finsupp.filter_smul }

omit [AddCommMonoid M] in
/-- The value of the projection to nonnegative powers of `z`. -/
theorem polynomialPositivePart_apply (f : LoopPolynomials C M ℤ) (m : M) (k : ℤ) :
    polynomialPositivePart (𝕜 := 𝕜) f m k = if 0 ≤ k then f m k else 0 := by
  change (Finsupp.filter (fun k : ℤ => 0 ≤ k) (f m)) k = _
  exact Finsupp.filter_apply _ _ _

/-- The projection of the formal loop module to its nonnegative powers of `z` along its strictly
negative powers. Its range and its kernel are the two halves of the polarization. -/
@[blueprint "formal_loop_positive_part"]
def positivePart :
    formalLoopModule G F hF degM energy (fun k : ℤ => 2 * k) level →ₗ[𝕜]
      formalLoopModule G F hF degM energy (fun k : ℤ => 2 * k) level :=
  map (loopDegreePiece G degM fun k : ℤ => 2 * k) (loopFiltration F energy level)
    (loopFiltration_antitone F hF energy level)
    (loopDegreePiece G degM fun k : ℤ => 2 * k) (loopFiltration F energy level)
    (loopFiltration_antitone F hF energy level) polynomialPositivePart 0
    (fun w x hx m k => by
      rw [polynomialPositivePart_apply, add_zero]
      split_ifs
      · exact hx m k
      · exact Submodule.zero_mem _)
    (fun n x hx m k hm hk => by
      rw [polynomialPositivePart_apply]
      split_ifs
      · exact hx m k hm hk
      · exact Submodule.zero_mem _)

variable {C' : Type} [AddCommGroup C'] [Module 𝕜 C']
  (G' : ℤ → Submodule 𝕜 C') (F' : ℕ → Submodule 𝕜 C') (hF' : Antitone F')

/-- Apply a linear map to the coefficient of `z^k` of a loop polynomial in `Q` and `z^(±1)`. -/
def polynomialModeMap (f : C →ₗ[𝕜] C') (k : ℤ) :
    LoopPolynomials C M ℤ →ₗ[𝕜] LoopPolynomials C' M Unit :=
  Finsupp.mapRange.linearMap (Finsupp.lsingle () ∘ₗ f ∘ₗ Finsupp.lapply k)

omit [AddCommMonoid M] in
/-- The value of the map extracting the coefficient of `z^k`. -/
theorem polynomialModeMap_apply (f : C →ₗ[𝕜] C') (k : ℤ) (x : LoopPolynomials C M ℤ) (m : M)
    (u : Unit) : polynomialModeMap f k x m u = f (x m k) := by
  cases u
  simp [polynomialModeMap]

/-- Apply a continuous linear map of coefficients that shifts degrees by `c` to the coefficient of
`z^k` of an element of the formal loop module. -/
@[blueprint "formal_loop_mode_map"]
def modeMap (f : C →ₗ[𝕜] C') (c : ℤ) (hG : ∀ w x, x ∈ G w → f x ∈ G' (w + c))
    (hFF : ∀ n x, x ∈ F n → f x ∈ F' n) (k : ℤ) :
    formalLoopModule G F hF degM energy (fun k : ℤ => 2 * k) level →ₗ[𝕜]
      formalLoopModule G' F' hF' degM energy (fun _ : Unit => 0) (fun _ => 0) :=
  shiftedMap (loopDegreePiece G degM fun k : ℤ => 2 * k) (loopFiltration F energy level)
    (loopFiltration_antitone F hF energy level)
    (loopDegreePiece G' degM fun _ : Unit => 0) (loopFiltration F' energy fun _ => 0)
    (loopFiltration_antitone F' hF' energy fun _ => 0)
    (polynomialModeMap f k) (c - 2 * k) (level k + 1)
    (fun w x hx m u => by
      rw [polynomialModeMap_apply]
      have h := hG _ _ (hx m k)
      have hw : w + (c - 2 * k) - degM m - 0 = w - degM m - 2 * k + c := by ring
      show f ((x m) k) ∈ G' (w + (c - 2 * k) - degM m - 0)
      rw [hw]
      exact h)
    (fun n x hx m u hm _ => by
      rw [polynomialModeMap_apply]
      refine hFF n _ (hF (Nat.le_add_right n (level k + 1)) (hx m k ?_ ?_))
      · exact hm.trans_le (Nat.cast_le.2 (Nat.le_add_right _ _))
      · omega)

end HodgeAtoms.FormalLoop
