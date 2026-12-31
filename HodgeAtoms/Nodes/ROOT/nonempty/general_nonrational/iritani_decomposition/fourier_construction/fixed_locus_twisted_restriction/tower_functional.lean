module
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Fintype.BigOperators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matching_sum

public noncomputable section
namespace HodgeAtoms

/-- The ordered cotangent expansion on an ordinary source cycle. Fixing the
lift and correction `z` and the insertion test before restricting the cycle
gives one additive map on both the full tower and the component images. -/
def bigJFixed_towerFunctional {K M C H : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    [AddCommMonoid C] [AddCommMonoid H] {n : ℕ}
    (free : Finset (Fin n)) (k : Fin n → ℕ) (j : ℕ)
    (ψ : Fin (n+1) → Module.End K M) (E : Fin n → Module.End K M)
    (u : Fin n → (Module.End K M)ˣ)
    (nil : ∀ i ∉ free, IsNilpotent (ψ i.castSucc))
    (z : C →+ M) (test : M →+ H) : C →+ H :=
  (bigJFixed_matching_sum free k j ψ E u nil z test).choose

/-- Evaluate the tower functional in the original order of markings. The
free slots keep their prescribed powers. At every other slot the coefficient
of power `t i` has sign `(-1) ^ (t i + 1)`. -/
theorem bigJFixed_towerFunctional_eq_iff {K M C H : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    [AddCommMonoid C] [AddCommMonoid H] {n : ℕ}
    (free : Finset (Fin n)) (k : Fin n → ℕ) (j : ℕ)
    (ψ : Fin (n+1) → Module.End K M) (E : Fin n → Module.End K M)
    (u : Fin n → (Module.End K M)ˣ)
    (nil : ∀ i ∉ free, IsNilpotent (ψ i.castSucc))
    (z : C →+ M) (test : M →+ H) (x : C) (y : H) :
    bigJFixed_towerFunctional free k j ψ E u nil z test x = y ↔
      (∑ᶠ t : Fin n → ℕ, test (((List.ofFn fun a =>
        ψ a ^ (Fin.snoc (α := fun _ => ℕ) t j a)).prod *
        (List.ofFn fun i => if i ∈ free then (if t i = k i then (1 : Module.End K M) else 0)
          else (-1 : Module.End K M) ^ (t i + 1) * E i *
            (↑(u i ^ (-(t i : ℤ) - 1)) : Module.End K M)).prod) (z x))) = y := by
  obtain ⟨s, hs⟩ := (bigJFixed_matching_sum free k j ψ E u nil z test).choose_spec
  exact iff_of_eq (congrArg (· = y) (hs x).1)

end HodgeAtoms
