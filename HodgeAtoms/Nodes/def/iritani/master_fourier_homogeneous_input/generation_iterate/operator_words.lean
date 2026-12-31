module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation_iterate.words_mod_level
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

public section

namespace HodgeAtoms

/-- Iterated generation for words given by shift operators. Let `Ψ o k` be linear operators which
compose by adding offsets and shifts. Suppose the inputs of each weight are stable under the unit
shift `Ψ 0 1`, which raises the weight by two, and that every input is a frame input plus the unit
shift of an input of weight smaller by two plus the operator `Ψ y (-1)` at an input of weight
smaller by `b`. Then every combination `v` of the words with `j` shifts of the second kind is,
modulo the words with at least `k` shifts, a sum of the words with fewer than `k` shifts of frame
inputs, one for each word, and this sum is again a combination of words of the first type. -/
@[blueprint "fourier_words_mod_level_of_operator"]
theorem exists_frame_words_of_operator {G V : Type*} [AddCommGroup G] [AddCommGroup V] [Module ℂ V]
    (Ψ : G → ℤ → V →ₗ[ℂ] V)
    (hcomp : ∀ o k o' k' v, Ψ o k (Ψ o' k' v) = Ψ (o + o') (k + k') v) (y : G) (b : ℤ)
    (inp frame : ℤ → V → Prop)
    (inp_zero : ∀ w, inp w 0) (inp_add : ∀ w u u', inp w u → inp w u' → inp w (u + u'))
    (inp_smul : ∀ w (c : ℂ) u, inp w u → inp w (c • u))
    (frame_zero : ∀ w, frame w 0)
    (frame_add : ∀ w u u', frame w u → frame w u' → frame w (u + u'))
    (frame_smul : ∀ w (c : ℂ) u, frame w u → frame w (c • u))
    (hshift : ∀ w u, inp w u → inp (w + 2) (Ψ 0 1 u))
    (hid : ∀ w u, inp w u → Ψ 0 0 u = u)
    (gen : ∀ w u, inp w u → ∃ u₀, frame w u₀ ∧ ∃ u₁, inp (w - 2) u₁ ∧ ∃ u₂, inp (w - b) u₂ ∧
      u = u₀ + Ψ 0 1 u₁ + Ψ y (-1) u₂)
    (w : ℤ) (k : ℕ) (v : V)
    (hv : v ∈ Submodule.span ℂ {x | ∃ (j : ℕ) (u : V), inp (w - b * (j : ℤ)) u ∧
      x = Ψ (j • y) (-(j : ℤ)) u}) :
    ∃ u : ℕ → ℕ → V, (∀ i j : ℕ, frame (w - 2 * (i : ℤ) - b * (j : ℤ)) (u i j)) ∧
      ∑ n ∈ Finset.range k, ∑ q ∈ Finset.antidiagonal n,
          Ψ (q.2 • y) ((q.1 : ℤ) - q.2) (u q.1 q.2) ∈
        Submodule.span ℂ {x | ∃ (j : ℕ) (u : V), inp (w - b * (j : ℤ)) u ∧
          x = Ψ (j • y) (-(j : ℤ)) u} ∧
      v - ∑ n ∈ Finset.range k, ∑ q ∈ Finset.antidiagonal n,
          Ψ (q.2 • y) ((q.1 : ℤ) - q.2) (u q.1 q.2) ∈
        Submodule.span ℂ {x | ∃ i j : ℕ, k ≤ i + j ∧ ∃ u : V,
          inp (w - 2 * (i : ℤ) - b * (j : ℤ)) u ∧ x = Ψ (j • y) ((i : ℤ) - j) u} := by
  let P : ℤ → Submodule ℂ V := fun w =>
    { carrier := {u | inp w u}
      add_mem' := fun {u u'} h h' => inp_add w u u' h h'
      zero_mem' := inp_zero w
      smul_mem' := fun c u h => inp_smul w c u h }
  let Q : ℤ → Submodule ℂ V := fun w =>
    { carrier := {u | frame w u}
      add_mem' := fun {u u'} h h' => frame_add w u u' h h'
      zero_mem' := frame_zero w
      smul_mem' := fun c u h => frame_smul w c u h }
  let W : ℕ → ℕ → V →ₗ[ℂ] V := fun i j => Ψ (j • y) ((i : ℤ) - j)
  have hgen : ∀ w, ∀ u ∈ P w, ∃ u₀ ∈ Q w, ∃ u₁ ∈ P (w - 2), ∃ u₂ ∈ P (w - b),
      ∀ i j, W i j u = W i j u₀ + W (i + 1) j u₁ + W i (j + 1) u₂ := by
    intro w u hu
    obtain ⟨u₀, h₀, u₁, h₁, u₂, h₂, he⟩ := gen w u hu
    refine ⟨u₀, h₀, u₁, h₁, u₂, h₂, fun i j => ?_⟩
    have e₁ : ((i : ℤ) - j) + 1 = ((i + 1 : ℕ) : ℤ) - j := by push_cast; ring
    have e₂ : ((i : ℤ) - j) + -1 = (i : ℤ) - ((j + 1 : ℕ) : ℤ) := by push_cast; ring
    show Ψ (j • y) ((i : ℤ) - j) u = Ψ (j • y) ((i : ℤ) - j) u₀ +
      Ψ (j • y) (((i + 1 : ℕ) : ℤ) - j) u₁ + Ψ ((j + 1) • y) ((i : ℤ) - ((j + 1 : ℕ) : ℤ)) u₂
    rw [congrArg (Ψ (j • y) ((i : ℤ) - j)) he, map_add, map_add, hcomp, hcomp, add_zero, e₁, e₂,
      ← succ_nsmul]
  have hpow : ∀ (i : ℕ) (w : ℤ) (u : V), inp w u → inp (w + 2 * (i : ℤ)) (Ψ 0 (i : ℤ) u) := by
    intro i
    induction i with
    | zero =>
      intro w u hu
      rw [Nat.cast_zero, hid w u hu, mul_zero, add_zero]
      exact hu
    | succ i ih =>
      intro w u hu
      have h := hshift _ _ (ih w u hu)
      have e₁ : w + 2 * (i : ℤ) + 2 = w + 2 * ((i + 1 : ℕ) : ℤ) := by push_cast; ring
      have e₂ : (1 : ℤ) + (i : ℤ) = ((i + 1 : ℕ) : ℤ) := by push_cast; ring
      rwa [hcomp, add_zero, e₁, e₂] at h
  have hle : ∀ k : ℕ, Submodule.span ℂ {x | ∃ i j : ℕ, k ≤ i + j ∧ ∃ u : V,
        inp (w - 2 * (i : ℤ) - b * (j : ℤ)) u ∧ x = Ψ (j • y) ((i : ℤ) - j) u} ≤
      Submodule.span ℂ {x | ∃ (j : ℕ) (u : V), inp (w - b * (j : ℤ)) u ∧
        x = Ψ (j • y) (-(j : ℤ)) u} := by
    intro k
    refine Submodule.span_mono ?_
    rintro x ⟨i, j, -, u, hu, rfl⟩
    refine ⟨j, Ψ 0 (i : ℤ) u, ?_, ?_⟩
    · have h := hpow i _ u hu
      have e : w - 2 * (i : ℤ) - b * (j : ℤ) + 2 * (i : ℤ) = w - b * (j : ℤ) := by ring
      rwa [e] at h
    · rw [hcomp, add_zero, neg_add_eq_sub]
  have hv₀ : v ∈ Submodule.span ℂ {x | ∃ i j : ℕ, 0 ≤ i + j ∧
      ∃ u ∈ P (w - 2 * (i : ℤ) - b * (j : ℤ)), x = W i j u} := by
    refine Submodule.span_mono ?_ hv
    rintro x ⟨j, u, hu, rfl⟩
    refine ⟨0, j, Nat.zero_le _, u, ?_, ?_⟩
    · show inp (w - 2 * ((0 : ℕ) : ℤ) - b * (j : ℤ)) u
      rwa [Nat.cast_zero, mul_zero, sub_zero]
    · show _ = Ψ (j • y) (((0 : ℕ) : ℤ) - j) u
      rw [Nat.cast_zero, zero_sub]
  obtain ⟨u, hu, hd⟩ := exists_frame_words_mod_level 2 b W P Q hgen w k v hv₀
  refine ⟨u, hu, ?_, hd⟩
  have h := sub_mem hv (hle k hd)
  rwa [sub_sub_cancel] at h

end HodgeAtoms
