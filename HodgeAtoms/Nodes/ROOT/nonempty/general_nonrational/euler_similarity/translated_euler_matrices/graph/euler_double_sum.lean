module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Basic.Complex.Basic

public section

open scoped BigOperators

namespace HodgeAtoms

/-- Double sums of Euler products land in a complex subalgebra of a product, paired with the
image of the corresponding sums under a ring homomorphism. -/
theorem novikovGraph_eulerDoubleSum {A R S I : Type*} [Ring A] [Ring R] [Ring S]
    [Algebra ℂ A] [Algebra ℂ S] [Fintype I]
    (G : Subalgebra ℂ (A × S)) (ψ : R →+* S)
    (w : I → A) (w' : I → R)
    (c : I → I → A) (c' : I → I → R)
    (d : I → A) (d' : I → R)
    (hw : ∀ i, (w i, ψ (w' i)) ∈ G)
    (hc : ∀ i k, (c i k, ψ (c' i k)) ∈ G)
    (hd : ∀ k, (d k, ψ (d' k)) ∈ G) :
    (∑ i, ∑ k, w i * c i k * d k, ψ (∑ i, ∑ k, w' i * c' i k * d' k)) ∈ G := by
  have h : (∑ i, ∑ k, (w i, ψ (w' i)) * (c i k, ψ (c' i k)) * (d k, ψ (d' k))) ∈ G :=
    G.sum_mem (fun i _ => G.sum_mem (fun k _ =>
      G.mul_mem (G.mul_mem (hw i) (hc i k)) (hd k)))
  have hpair :
      (∑ i, ∑ k, (w i, ψ (w' i)) * (c i k, ψ (c' i k)) * (d k, ψ (d' k))) =
        (∑ i, ∑ k, w i * c i k * d k, ψ (∑ i, ∑ k, w' i * c' i k * d' k)) := by
    apply Prod.ext
    · simp only [Prod.fst_sum, Prod.fst_mul]
    · simp only [Prod.snd_sum, Prod.snd_mul, map_sum, map_mul]
  rw [hpair] at h
  exact h

end HodgeAtoms
