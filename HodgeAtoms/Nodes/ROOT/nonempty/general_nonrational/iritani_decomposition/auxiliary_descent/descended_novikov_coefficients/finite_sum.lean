module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates

public section

open scoped Classical

namespace HodgeAtoms

open BlowupCoefficientRings

/-- The substitution of the `S`-variable loses no information: the pair of its two coordinate
maps is injective when the exponent `s` is nonzero. -/
theorem blowupSubstitutionCoordinates_injective (A : Type) [AddCommGroup A] (s : ℕ) (hs : s ≠ 0) :
    Function.Injective fun v : A × (Fin 3 → ℤ) =>
      ((blowupSubstitutionCoordinates A s).1 v, (blowupSubstitutionCoordinates A s).2 v) := by
  intro v w h
  have h1 := congrArg (fun p => p.1.1) h
  have h2 := congrArg (fun p => p.1.2 0) h
  have h3 := congrArg (fun p => p.1.2 1) h
  have h4 := congrArg Prod.snd h
  change v.1 = w.1 at h1
  change v.2 0 = w.2 0 at h2
  change v.2 1 + v.2 2 = w.2 1 + w.2 2 at h3
  change (s : ℤ) * v.2 2 = (s : ℤ) * w.2 2 at h4
  have h5 : v.2 2 = w.2 2 := mul_left_cancel₀ (by exact_mod_cast hs) h4
  refine Prod.ext h1 (funext fun i => ?_)
  fin_cases i
  · exact h2
  · change v.2 1 = w.2 1
    omega
  · exact h5

/-- Read a value along an injective substitution: if each source coefficient is the finite sum
of the terms over its index, then the target coefficient at `q` is the finite sum of the terms
over all indices substituted to `q`. -/
theorem finsum_of_injective_substitution {D C Q : Type*} (κ : D → C) (sub : C → Q)
    (hsub : Function.Injective sub) (q : Q) (g : D → ℂ) (V : ℂ) (R : C → ℂ)
    (h1 : ∀ c, sub c = q → V = R c) (h2 : (∀ c, sub c ≠ q) → V = 0)
    (hR : ∀ c, (Function.support fun δ => if κ δ = c then g δ else 0).Finite ∧
      R c = ∑ᶠ δ, if κ δ = c then g δ else 0) :
    (Function.support fun δ => if sub (κ δ) = q then g δ else 0).Finite ∧
      V = ∑ᶠ δ, if sub (κ δ) = q then g δ else 0 := by
  by_cases h : ∃ c, sub c = q
  · obtain ⟨c, hc⟩ := h
    have hfun : (fun δ => if sub (κ δ) = q then g δ else 0) =
        fun δ => if κ δ = c then g δ else 0 := by
      funext δ
      exact if_congr ⟨fun h' => hsub (h'.trans hc.symm), fun h' => h' ▸ hc⟩ rfl rfl
    rw [hfun, h1 c hc]
    exact hR c
  · have hfun : (fun δ => if sub (κ δ) = q then g δ else 0) = fun _ => (0 : ℂ) := by
      funext δ
      exact ite_eq_right fun h' => h ⟨κ δ, h'⟩
    rw [hfun, h2 fun c hc => h ⟨c, hc⟩, finsum_zero]
    exact ⟨by simp, rfl⟩

end HodgeAtoms
