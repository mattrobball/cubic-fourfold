module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_functional
import Mathlib.Algebra.BigOperators.Ring.List
public section
namespace HodgeAtoms

/-- With no occupied slot the entire tower evaluates at the prescribed
descendant indices, including when there are no incoming marks. -/
theorem bigJFixed_zero_arms {K M C H : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    [AddCommMonoid C] [AddCommMonoid H] {n : ℕ}
    (free : Finset (Fin n)) (k : Fin n → ℕ) (j : ℕ)
    (ψ : Fin (n+1) → Module.End K M) (E : Fin n → Module.End K M)
    (u : Fin n → (Module.End K M)ˣ)
    (nil : ∀ i ∉ free, IsNilpotent (ψ i.castSucc))
    (z : C →+ M) (test : M →+ H) (x : C) (hf : free = Finset.univ) :
    bigJFixed_towerFunctional free k j ψ E u nil z test x =
      test ((List.ofFn fun a => ψ a ^ (Fin.snoc (α := fun _ => ℕ) k j a)).prod (z x)) := by
  subst free
  apply (bigJFixed_towerFunctional_eq_iff _ k j ψ E u nil z test x _).mpr
  rw [finsum_eq_single _ k]
  · simp
  · intro t ht
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ht
    simp only [Finset.mem_univ,ite_true]
    have h : (List.ofFn fun l => if t l = k l then (1 : Module.End K M) else 0).prod = 0 :=
      List.prod_eq_zero (List.mem_ofFn.mpr ⟨i,ite_eq_right hi⟩)
    rw [h,mul_zero,LinearMap.zero_apply,map_zero]
end HodgeAtoms
