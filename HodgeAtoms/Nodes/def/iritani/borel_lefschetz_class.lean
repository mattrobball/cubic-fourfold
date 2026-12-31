module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.borel_gysin_global
public import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers_public.borelLambda
import Mathlib.Algebra.Algebra.Bilinear
import HodgeAtoms.Nodes.def.iritani.borel_compatible_boundary
import HodgeAtoms.Nodes.def.iritani.borel_global_res_mul
import HodgeAtoms.Nodes.def.iritani.borel_lefschetz_injective
import HodgeAtoms.Nodes.def.iritani.borel_gysin_global.api
import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers_public.borelLambda.api

public section

namespace HodgeAtoms

/-- Lifting a Lefschetz class suffices for regularity of the Borel parameter. -/
theorem borelLambda_injective_of_lefschetz_class (Z : Type) [TopologicalSpace Z]
    [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]
    (a : borelCohomology (ModuleCat.of ℂ ℂ) Z 2) (n : ℕ)
    (htop : ∀ (x : OrdinaryCohomologyRing Z ℂ) j, 2 * n < j → x j = 0) :
    let t := DirectSum.of (borelRingFamily Z) 2 a
    let l := borelGlobalRes Z t
    (∀ j : ℕ, (j : ℤ) ≤ n → ∀ x : OrdinaryCohomologyRing Z ℂ,
      (∀ i : ℕ, (i : ℤ) ≠ (n : ℤ) + j → x i = 0) →
      ∃! y : OrdinaryCohomologyRing Z ℂ,
        (∀ i : ℕ, (i : ℤ) ≠ (n : ℤ) - j → y i = 0) ∧ l ^ j * y = x) →
    Function.Injective (fun x : BorelCohomologyRing Z ℂ => borelLambda Z ℂ * x) := by
  intro t l hl
  obtain ⟨δ, hdeg, hk, hker, hd⟩ := exists_borel_compatible_boundary Z n htop
  let O := fun k : ℕ =>
    ((TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)
  have shift (V : ℕ → Type) [∀ i, AddCommMonoid (V i)] [DirectSum.GSemiring V]
      (v : V 2) (k : ℤ) (x : DirectSum ℕ V) (hx : ∀ j : ℕ, (j : ℤ) ≠ k → x j = 0)
      (j : ℕ) (hj : (j : ℤ) ≠ k + 2) : (DirectSum.of V 2 v * x) j = 0 := by
    by_cases hk : k < 0
    · have he : x = 0 := DirectSum.ext fun i => hx i (by omega)
      rw [he, mul_zero, DirectSum.zero_apply]
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, (m : ℤ) = k := ⟨k.toNat, by omega⟩
    have he : x = DirectSum.of V m (x m) := by
      apply DirectSum.ext
      intro i
      by_cases hi : i = m
      · subst i
        rw [DirectSum.of_eq_same]
      rw [hx i (by omega), DirectSum.of_eq_of_ne (β := V) m i _ hi]
    rw [he, DirectSum.of_mul_of]
    exact DirectSum.of_eq_of_ne (β := V) (2 + m) j _ (by omega)
  refine borelLambda_injective_of_lefschetz Z δ hdeg hk hker (LinearMap.mulLeft ℂ t)
    (LinearMap.mulLeft ℂ l) 1 (.inl rfl) (shift (borelRingFamily Z) a) ?_ ?_
    (borelGlobalRes_mul Z t) ?_ n htop ?_
  · have he : l = DirectSum.of O 2 (borelStageRes Z 2 2 a) := borelGlobalRes_of Z 2 a
    rw [he]
    exact shift O (borelStageRes Z 2 2 a)
  · intro x
    change t * (borelLambda Z ℂ * x) = borelLambda Z ℂ * (t * x)
    rw [← mul_assoc, ← mul_assoc, borelLambda_comm Z ℂ t]
  · intro x
    rw [one_smul]
    exact hd a x
  · intro j hj x hx
    simp only [LinearMap.pow_mulLeft, LinearMap.mulLeft_apply]
    exact hl j hj x hx

end HodgeAtoms
