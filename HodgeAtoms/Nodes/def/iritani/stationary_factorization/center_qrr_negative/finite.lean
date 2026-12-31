module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.word_flow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.stage_parity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.loop_coordinates
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function_public.jStage
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.stage_small
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.j_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.correlator_facts
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_nonneg.words.input
import Mathlib.Tactic

public section
open scoped Classical TensorProduct
namespace HodgeAtoms.QRR

/-- A negative mode of the stage J-function for a finite sum of single-mode
inputs. The label set need not inject into order-index pairs. -/
theorem loopCoord_jStage_neg_finite {Γ J H I : Type} [AddCommMonoid Γ]
    [LinearOrder J] [Fintype J] [Ring H] [Algebra ℂ H] [Fintype I] [DecidableEq I]
    (degΓ : Γ →+ ℤ) (ω : Γ → ℝ) (w : J → ℤ) (pos : J → ℕ)
    (hΓ : ∀ d, Even (degΓ d))
    (hω : ∀ d e, ω (d + e) = ω d + ω e) (hω0 : ∀ d, 0 ≤ ω d)
    (φ : Module.Basis I ℂ H) (deg : I → ℕ) (dual : I → H) (M : ℕ) (c : ℕ → H)
    (corr : ∀ m : ℕ, Γ → (Fin m → H) → (Fin m → ℕ) → Polynomial ℂ)
    (hcp : ∀ m d (v : Fin m → I) k, Odd (∑ i, deg (v i)) → corr m d (fun i => φ (v i)) k = 0)
    (hc2 : ∀ m a k, m ≤ 2 → corr m 0 a k = 0)
    (hbound : ∀ m d, ∃ B, ∀ a k, B < ∑ i, k i → corr m d a k = 0)
    (n : ℕ) (hP : IsSuperParity (stageParity degΓ ω w pos n))
    (D : Finset Γ) (hD : ∀ d, d ∉ D →
      Ideal.Quotient.mk (filtration ω w pos n) (polyMonomial Γ w 0 d) = 0)
    (pow : J → ℕ) (cls : J → I) (hp : ∀ j, ((deg (cls j) : ℤ) : ZMod 2) = w j)
    (x : J → Stage ω w pos n) (hx : ∀ j, x j ∈ stageParity degΓ ω w pos n (w j))
    (hx0 : ∀ j, x j ∈ stageSmall ω w pos n)
    (q : ℕ) (b : I) :
    let t : LoopStage ω w pos H n := ∑ j, HahnSeries.single (pow j : ℤ) (x j) ⊗ₜ[ℂ] φ (cls j)
    loopCoord ω w pos φ n (-(q : ℤ) - 1) b (jStage degΓ ω w pos corr φ deg dual M c n t) =
      wordSeries w (3 * (n + 1)) (fun m v =>
        ∑ d ∈ D, Ideal.Quotient.mk (filtration ω w pos n) (polyMonomial Γ w 0 d) *
          Polynomial.aeval (stageLambda ω w pos n 1)
            ((∏ i, (-1 : ℤ) ^ pow (v i)) •
              ∑ e, (-1) ^ deg e *
                ((∑ j ∈ Finset.range (M+1), Polynomial.monomial j (φ.repr (c j * dual e) b)) *
                  corr (m+1) d (fun j => φ ((Fin.snoc (α := fun _ => I) (cls ∘ v) e :
                    Fin (m+1) → I) j)) (Fin.snoc (α := fun _ => ℕ) (pow ∘ v) q)))) x := by
  intro t
  let K := 3 * (n+1)
  obtain ⟨B₀,hB₀⟩ := exists_common_bound D K
    (fun m d B => ∀ a k, B ≤ ∑ i, k i → corr (m+1) d a k = 0) (by
      intro m d
      obtain ⟨B,hB⟩ := hbound (m+1) d
      exact ⟨B+1,fun B' h a k hk => hB a k (by omega)⟩)
  let B := B₀ + Finset.univ.sup pow + 1
  let u : J → Fin B × I := fun j => (⟨pow j, by
    have h := Finset.le_sup (f := pow) (Finset.mem_univ j)
    dsimp only [B]; omega⟩, cls j)
  have hu : ∀ j, Odd (deg (u j).2 : ℤ) ↔ Odd (w j) :=
    fun j => odd_iff_of_cast_eq (hp j)
  have ht : ∀ k a, loopCoord ω w pos φ n k a t ∈
      stageParity degΓ ω w pos n ((deg a : ℤ) : ZMod 2) := by
    intro k a
    dsimp only [t]
    rw [map_sum]
    refine AddSubgroup.sum_mem _ fun j _ => ?_
    rw [loopCoord_tmul, φ.repr_self, Finsupp.single_apply, HahnSeries.coeff_single]
    by_cases h : cls j = a
    · subst a
      rw [ite_eq_left rfl, one_smul, (hp j)]
      split
      · exact hx j
      · exact zero_mem _
    · rw [ite_eq_right h, zero_smul]; exact zero_mem _
  have hs : ∀ (k : ℕ) a, loopCoord ω w pos φ n k a t ∈ stageSmall ω w pos n := by
    intro k a
    dsimp only [t]
    rw [map_sum]
    refine AddSubgroup.sum_mem _ fun j _ => ?_
    rw [loopCoord_tmul, HahnSeries.coeff_single]
    refine stageSmall_smul ω w pos n _ _ ?_
    split
    · exact hx0 j
    · exact zero_mem _
  have ht0 : loopCoord ω w pos φ n (-(q : ℤ) - 1) b t = 0 := by
    dsimp only [t]
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [loopCoord_tmul, HahnSeries.coeff_single_of_ne (by omega), smul_zero]
  rw [loopCoord_jStage_neg degΓ ω w pos φ deg hΓ n hP corr hcp hc2 dual M c t ht
    (stageSmall ω w pos n) K (stageSmall_prod w pos hω hω0 n) hs D hD B
    (hB₀ B (by dsimp only [B]; omega)) q b ht0]
  refine (wordSeries_finite_input ω w pos φ deg n B K u hu x _).trans ?_
  refine congrArg (fun F => wordSeries w K F x) ?_
  funext m v
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_zsmul, mul_smul_comm]
  rfl

end HodgeAtoms.QRR
