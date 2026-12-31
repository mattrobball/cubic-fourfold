module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_vertex_sum

public section
open scoped TensorProduct Nat
open Finset
namespace HodgeAtoms
open QRR

/-- Sum over labelled branches at the first m slots of a stage correlator,
keeping the last insertion fixed and the Koszul twists in their original order. -/
theorem bigJFixed_marked_correlator
    {Γ Γ₀ J H I β : Type} [AddCommMonoid Γ] [LinearOrder J]
    [AddCommGroup H] [Module ℂ H] [Fintype I] [Fintype β]
    (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ) (degΓ : Γ →+ ℤ)
    (corr : ∀ m : ℕ, Γ₀ → (Fin m → H) → (Fin m → ℕ) → LaurentPolynomial ℂ)
    (basis : Module.Basis I ℂ H) (deg : I → ℕ) (n : ℕ) {m : ℕ} (d : Γ₀)
    (k : Fin (m+1) → ℕ) (last : EulerStage ω degx pos n ⊗[ℂ] H)
    (g : β → ℕ → EulerStage ω degx pos n ⊗[ℂ] H) (μ : β → ℕ) :
    ∑ b : Fin m → β, algebraMap ℚ ℂ
        ((#{σ : Fin (∑ i, μ (b i)) → Fin m | ∀ i, #{j | σ j = i} = μ (b i)} : ℚ) /
          ((∑ i, μ (b i))! : ℚ)) •
        eulerStageCorrelator ω degx pos degΓ corr basis deg n d
          (Fin.snoc (fun j => g (b j) (k j.castSucc)) last) k =
      eulerStageCorrelator ω degx pos degΓ corr basis deg n d
        (Fin.snoc (fun j : Fin m =>
          ∑ c, algebraMap ℚ ℂ (1 / ((μ c)! : ℚ)) • g c (k j.castSucc)) last) k := by
  classical
  let S := EulerStage ω degx pos n
  let M := ℕ → S ⊗[ℂ] H
  simp only [eulerStageCorrelator_def, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  let a (j : Fin (m+1)) : S ⊗[ℂ] H →ₗ[ℂ] S :=
    (eulerStageTwist ω degx pos degΓ
      (∑ l : Fin (m+1), if l < j then (deg (i l) : ℤ) else 0) n).toLinearMap.comp
        (((basis.baseChange S).coord (i j)).restrictScalars ℂ)
  let u (j : Fin m) : M →ₗ[ℂ] S := (a j.castSucc).comp (LinearMap.proj (k j.castSucc))
  let v := laurentToEulerStage ω degx pos n (corr (m+1) d (fun j => basis (i j)) k)
  let B := (LinearMap.mulRight ℂ (a (Fin.last m) last * v)).compMultilinearMap
    ((MultilinearMap.mkPiAlgebraFin ℂ m S).compLinearMap u)
  have hB (x : Fin m → M) :
      B x = (List.ofFn fun j : Fin (m+1) => a j
        ((Fin.snoc (α := fun _ => S ⊗[ℂ] H) (fun l : Fin m => x l (k l.castSucc)) last) j)).prod *
          v := by
    rw [List.ofFn_succ_last, List.prod_append, List.prod_singleton]
    simp only [Fin.snoc_last, Fin.snoc_castSucc, mul_assoc]
    rfl
  have h := marked_vertex_sum B g μ
  have hg : (∑ c, algebraMap ℚ ℂ (1 / ((μ c)! : ℚ)) • g c) =
      fun l => ∑ c, algebraMap ℚ ℂ (1 / ((μ c)! : ℚ)) • g c l := by
    funext l
    rw [Finset.sum_apply]
    rfl
  rw [hg] at h
  simp only [hB] at h
  exact h

end HodgeAtoms
