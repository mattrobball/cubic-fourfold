module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.word_flow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.loop_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.word_twist
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_nonneg.words.fibers
import Mathlib.Tactic

public section
open scoped TensorProduct
namespace HodgeAtoms.QRR

/-- The word series appearing in a negative J mode on a finite input.
Labels with the same descendant order and class are separated before the
signs from evaluating at negative psi are moved to the word evaluation. -/
theorem wordSeries_finite_input {Γ J H I : Type} [AddCommMonoid Γ] [LinearOrder J]
    [Fintype J] [Ring H] [Algebra ℂ H] [Fintype I] [DecidableEq I]
    (ω : Γ → ℝ) (w : J → ℤ) (pos : J → ℕ) (φ : Module.Basis I ℂ H)
    (deg : I → ℕ) (n B K : ℕ) (b : J → Fin B × I)
    (hb : ∀ j, Odd (deg (b j).2 : ℤ) ↔ Odd (w j))
    (x : J → Stage ω w pos n)
    (F : ∀ k, (Fin k → Fin B × I) → Stage ω w pos n) :
    let t : LoopStage ω w pos H n := ∑ j,
      (HahnSeries.single ((b j).1.val : ℤ) (x j)) ⊗ₜ[ℂ] φ (b j).2
    wordSeries (fun l : Fin B × I => (deg l.2 : ℤ)) K F
        (fun l => ((-1 : ℤ) ^ l.1.val) • loopCoord ω w pos φ n (l.1.val : ℤ) l.2 t) =
      wordSeries w K (fun k v =>
        (∏ i, (-1 : ℤ) ^ (b (v i)).1.val) • F k (b ∘ v)) x := by
  intro t
  let c := fun j => (-1 : ℤ) ^ (b j).1.val
  have hinput : (fun l : Fin B × I =>
      ((-1 : ℤ) ^ l.1.val) • loopCoord ω w pos φ n (l.1.val : ℤ) l.2 t) =
      fun l => ∑ j, if b j = l then c j • x j else 0 := by
    funext l
    dsimp only [t]
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [loopCoord_tmul, φ.repr_self, Finsupp.single_apply, HahnSeries.coeff_single,
      Nat.cast_inj]
    by_cases h : b j = l
    · subst l; simp [c]
    · rw [ite_eq_right h]
      by_cases h₂ : (b j).2 = l.2
      · have h₁ : l.1.val ≠ (b j).1.val := fun e => h (Prod.ext (Fin.ext e.symm) h₂)
        simp [h₁]
      · simp [h₂]
  rw [hinput, wordSeries_def, wordSeries_def]
  refine Finset.sum_congr rfl fun k _ => congrArg _ ?_
  rw [wordSum_fiber_sum _ _ _ b (fun j => c j • x j), wordSum_def, wordSum_def]
  refine Finset.sum_congr rfl fun v _ => ?_
  let dg := fun j => (deg (b j).2 : ℤ)
  change wordProd (dg ∘ v) (fun i => c (v i) • x (v i)) * F k (b ∘ v) =
    wordProd (w ∘ v) (fun i => x (v i)) * ((∏ i, c (v i)) • F k (b ∘ v))
  rw [wordProd_zsmul (dg ∘ v) (fun i => c (v i)) (fun i => x (v i)),
    wordProd_congr_parity (dg ∘ v) (w ∘ v) (fun i => x (v i)) (fun i => hb (v i)),
    smul_mul_assoc, mul_smul_comm]

end HodgeAtoms.QRR
