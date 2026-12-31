module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.order_count
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section
namespace HodgeAtoms
open Finset
open scoped Classical
variable {m n s : ℕ} {D : Type} [Zero D]

/-- Every admissible arm permutation determines exactly one transported tuple.
The sum of its central and arm contributions is independent of the order. -/
theorem bigJFixed_tuple_orders (σ : Fin m → Fin s) (d : Fin s → D) (u : Fin n ↪ Fin s)
    (free : ∀ i, i ∉ Set.range u ↔ #{a | σ a = i} = 1 ∧ d i = 0)
    (C : Type) [Fintype C] (A : ℕ → D → Type) [∀ k b, Fintype (A k b)] :
    let k := fun j => #{a | σ a = u j}
    let T := C × (∀ j, A (k j) (d (u j)))
    ∀ z : T,
    let ok := fun (t : T) (π : Equiv.Perm (Fin n)) =>
      (∀ a j, σ a = u j → π j = j) ∧ (∀ j, d (u (π j)) = d (u j)) ∧
      t.1 = z.1 ∧ ∀ j, HEq (t.2 j) (z.2 (π j))
    Fintype.card (Σ t, {π // ok t π}) =
      #{τ : Equiv.Perm (Fin s) | τ ∘ σ = σ ∧ d ∘ τ.symm = d} ∧
    ∀ {M : Type} [AddCommMonoid M] (f : C → M) (g : ∀ k b, A k b → M)
      (t : T) (π : Equiv.Perm (Fin n)), ok t π →
      f t.1 + ∑ j, g _ _ (t.2 j) = f z.1 + ∑ j, g _ _ (z.2 j) := by
  intro k T z ok
  have labels (π : Equiv.Perm (Fin n)) (fix : ∀ a j, σ a = u j → π j = j)
      (j : Fin n) : k (π j) = k j :=
    (bigJFixed_order_labels σ u π fix j).choose
  constructor
  · refine Eq.trans ?_ (bigJFixed_order_count σ d u free T ok ?_ ?_)
    · have same {X : Type} (a b : Fintype X) : @Fintype.card X a = @Fintype.card X b := by
        rw [Subsingleton.elim a b]
      exact same _ _
    · intro π
      constructor
      · rintro ⟨t, h, hd, -⟩
        exact ⟨h, hd⟩
      · rintro ⟨h, hd⟩
        have e (j : Fin n) : A (k (π j)) (d (u (π j))) = A (k j) (d (u j)) :=
          congrArg₂ A (labels π h j) (hd j)
        exact ⟨(z.1, fun j => cast (e j) (z.2 (π j))), h, hd, rfl, fun j => cast_heq _ _⟩
    · intro π t t' h h'
      apply Prod.ext (h.2.2.1.trans h'.2.2.1.symm)
      funext j
      exact eq_of_heq ((h.2.2.2 j).trans (h'.2.2.2 j).symm)
  · intro M _ f g t π h
    rw [h.2.2.1]
    apply congrArg (f z.1 + ·)
    refine Eq.trans ?_ (Equiv.sum_comp π (fun j => g _ _ (z.2 j)))
    apply Finset.sum_congr rfl
    intro j _
    have transport {r r' : ℕ} {b b' : D} (hr : r' = r) (hb : b' = b)
        {a : A r b} {a' : A r' b'} (ha : HEq a a') : g _ _ a = g _ _ a' := by
      subst r' b'
      rw [eq_of_heq ha]
    exact transport (labels π h.1 j) (h.2.1 j) (h.2.2.2 j)

end HodgeAtoms
