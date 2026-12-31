module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Ring.Int.Parity

public section

namespace HodgeAtoms

/-- Transporting the argument of a family of functions along an equality of its
index does not change the value. -/
theorem family_cast_apply {ι : Type*} {X : ι → Type*} {β : Type*}
    (f : ∀ i, X i → β) {a b : ι} (h : a = b) (x : X a) :
    f b (h ▸ x) = f a x := by
  subst h
  rfl

/-- Dependent-codomain version of `family_cast_apply`. -/
theorem family_cast_apply_dep {ι : Type*} {X Y : ι → Type*}
    (f : ∀ i, X i → Y i) {a b : ι} (h : a = b) (x : X a) :
    f b (h ▸ x) = h ▸ f a x := by
  subst h
  rfl

universe u v w

/-- Casting the index type of a family preserves which root exponents support
its nonzero values. -/
theorem cast_index_support_parity {A B : Type u} {M : Type v}
    {H : Type w} [Zero H] (h : A = B)
    (root : A → ℤ) (f : A → M → H) (p : ℤ → Prop)
    (hf : ∀ x m, f x m ≠ 0 → p (root x)) :
    ∀ x m, (h ▸ f : B → M → H) x m ≠ 0 → p ((h ▸ root : B → ℤ) x) := by
  subst h
  exact hf

end HodgeAtoms
