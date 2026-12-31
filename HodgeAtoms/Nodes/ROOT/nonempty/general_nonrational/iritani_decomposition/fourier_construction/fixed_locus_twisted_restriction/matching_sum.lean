module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matching_caps
public import Mathlib.Data.Fintype.BigOperators

public section
namespace HodgeAtoms

/-- The ordered marked expansion is additive in the source class. All
inputs share one finite box of powers, even for noncommuting caps. -/
theorem bigJFixed_matching_sum {K M C H : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    [AddCommMonoid C] [AddCommMonoid H] {n : ℕ}
    (free : Finset (Fin n)) (k : Fin n → ℕ) (j : ℕ)
    (ψ : Fin (n+1) → Module.End K M) (E : Fin n → Module.End K M)
    (u : Fin n → (Module.End K M)ˣ)
    (nil : ∀ i ∉ free, IsNilpotent (ψ i.castSucc))
    (z : C →+ M) (test : M →+ H) :
    let term := fun (x : C) (t : Fin n → ℕ) => test (((List.ofFn fun a =>
        ψ a ^ (Fin.snoc (α := fun _ => ℕ) t j a)).prod *
        (List.ofFn fun i => if i ∈ free then (if t i = k i then (1 : Module.End K M) else 0)
          else (-1 : Module.End K M) ^ (t i + 1) * E i *
            (↑(u i ^ (-(t i : ℤ) - 1)) : Module.End K M)).prod) (z x))
    ∃ (v : C →+ H) (s : Finset (Fin n → ℕ)), ∀ x,
      v x = ∑ᶠ t, term x t ∧ Function.support (term x) ⊆ s := by
  classical
  intro term
  let b := fun i => if h : i ∈ free then {k i} else Finset.range (nil i h).choose
  let s := Fintype.piFinset b
  have bound (x : C) : Function.support (term x) ⊆ s := by
    intro t ht
    refine Fintype.mem_piFinset.mpr fun i => ?_
    by_contra hi
    apply ht
    dsimp only [term]
    by_cases h : i ∈ free
    · simp [b,h] at hi
      rw [List.prod_eq_zero (List.mem_ofFn.mpr ⟨i, by simp [h,hi]⟩), mul_zero]
      simp
    · simp [b,h] at hi
      have zero := pow_eq_zero_of_le hi (nil i h).choose_spec
      rw [List.prod_eq_zero (List.mem_ofFn.mpr ⟨i.castSucc, by rw [Fin.snoc_castSucc, zero]⟩), zero_mul]
      simp
  let v : C →+ H := {
    toFun := fun x => ∑ t ∈ s, term x t
    map_zero' := by simp [term]
    map_add' := by intros; simp [term, Finset.sum_add_distrib] }
  exact ⟨v,s,fun x => ⟨(finsum_eq_sum_of_support_subset _ (s := s) (bound x)).symm, bound x⟩⟩

end HodgeAtoms
