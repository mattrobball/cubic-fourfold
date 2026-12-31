module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Pi

public section

namespace HodgeAtoms

/-- A decomposition intertwining a family of operators also intertwines a
linear combination after the same change of coordinates on the three spaces. -/
theorem decomposition_intertwine_basisChange
    {K U V W J I : Type} [Field K] [Fintype I]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (Ψ Φ : U ≃ₗ[K] V × (J → W))
    (e : U ≃ₗ[K] U) (f : V ≃ₗ[K] V) (g : W ≃ₗ[K] W)
    (hΦ : ∀ x, Φ (e x) = (f (Ψ x).1, fun j => g ((Ψ x).2 j)))
    (c : I → K) (A : I → U → U) (B : I → V → V) (C : I → J → W → W)
    (A' : U → U) (B' : V → V) (C' : J → W → W)
    (hA : ∀ x, A' (e x) = e (∑ i, c i • A i x))
    (hB : ∀ x, B' (f x) = f (∑ i, c i • B i x))
    (hC : ∀ j x, C' j (g x) = g (∑ i, c i • C i j x))
    (hΨ : ∀ i x, Ψ (A i x) = (B i (Ψ x).1, fun j => C i j ((Ψ x).2 j)))
    (x : U) : Φ (A' x) = (B' (Φ x).1, fun j => C' j ((Φ x).2 j)) := by
  obtain ⟨y, rfl⟩ := e.surjective x
  rw [hA, hΦ, hΦ, map_sum]
  apply Prod.ext
  · simp only [LinearEquiv.map_smul, hΨ, Prod.fst_sum, Prod.smul_fst, hB]
  · funext j
    simp only [LinearEquiv.map_smul, hΨ, Prod.snd_sum, Prod.smul_snd, Pi.smul_apply,
      Finset.sum_apply, hC]

end HodgeAtoms
