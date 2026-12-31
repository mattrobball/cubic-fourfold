module

public import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Fintype.BigOperators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.block_product

public section

namespace HodgeAtoms

/-- Keep the curve, polynomial index, basis label and input position fixed
and group a sum by the images of the ordered remaining positions. On each
fiber a product followed by an additive map can be evaluated blockwise. -/
theorem finsum_list_fiber_after_prefix
    {D I U A B R H : Type*} [Semiring R] [AddCommMonoid H]
    (π : A → B) (hπ : ∀ b : B, Finite {a // π a = b})
    (d : D) (k : ℕ) (i : I) (u : U) (bs : List B)
    (term : D × ℕ × I × U × List A → H) (f : A → R) (g : R →+ H)
    (ht : ∀ xs : List A, xs.map π = bs →
      term (d, k, i, u, xs) = g (xs.map f).prod) :
    (∑ᶠ t : {t : D × ℕ × I × U × List A //
      (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.map π) = (d, k, i, u, bs)}, term t.val) =
      g (bs.map (fun b => ∑ᶠ a : {a // π a = b}, f a.val)).prod := by
  classical
  let S := {xs : List A // xs.map π = bs}
  let T := {t : D × ℕ × I × U × List A //
      (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.map π) = (d, k, i, u, bs)}
  let j : S → T := fun xs => ⟨(d, k, i, u, xs.val), by rw [xs.property]⟩
  have hj : Function.Bijective j := by
    constructor
    · exact fun x y h => Subtype.ext (congrArg (fun t : T => t.val.2.2.2.2) h)
    · rintro ⟨⟨d', k', i', u', xs⟩, h⟩
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, hs⟩ := h
      exact ⟨⟨xs, hs⟩, rfl⟩
  obtain ⟨hfin, he⟩ := finsum_list_map_fiber_prod π hπ f bs
  let : Finite S := hfin
  let : Finite T := Finite.of_surjective j hj.2
  let : Fintype S := Fintype.ofFinite _
  let : Fintype T := Fintype.ofFinite _
  rw [← he, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
  exact (Fintype.sum_equiv (Equiv.ofBijective j hj) _ _ fun xs =>
    (ht xs.val xs.property).symm).symm

end HodgeAtoms
