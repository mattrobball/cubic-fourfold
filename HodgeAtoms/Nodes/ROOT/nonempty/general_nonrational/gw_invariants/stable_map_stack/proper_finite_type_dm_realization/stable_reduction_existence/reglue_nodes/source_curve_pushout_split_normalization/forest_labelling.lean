module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.EquivFin

public section

universe u v w

namespace HodgeAtoms.Stack

/-- A finite graph with oriented edges and an orientation swap is a forest as soon as every
antisymmetric edge function over one field is a difference of vertex labels: then the same
holds over every field. -/
theorem exists_labelling_of_surjective_over_field {V : Type v} {W : Type w} [Finite W]
    (src tgt : W → V) (swap : W → W) (hswap : ∀ w, swap (swap w) = w)
    (hsrc : ∀ w, src (swap w) = tgt w) (htgt : ∀ w, tgt (swap w) = src w)
    (hne : ∀ w, swap w ≠ w) {k : Type u} [Field k]
    (hk : ∀ b : W → k, (∀ w, b (swap w) = -b w) → ∃ a : V → k, ∀ w, a (src w) - a (tgt w) = b w)
    {κ : Type*} [Field κ] (b : W → κ) (hb : ∀ w, b (swap w) = -b w) :
    ∃ a : V → κ, ∀ w, a (src w) - a (tgt w) = b w := by
  classical
  have := Fintype.ofFinite W
  have hsep : ∀ e : W, ∃ χ : V → κ, χ (src e) - χ (tgt e) = 1 ∧
      ∀ f, f ≠ e → f ≠ swap e → χ (src f) = χ (tgt f) := by
    intro e
    have hswape : ∀ f, swap f = e ↔ f = swap e := fun f =>
      ⟨fun h => by rw [← h, hswap], fun h => by rw [h, hswap]⟩
    have hswape' : ∀ f, swap f = swap e ↔ f = e := fun f =>
      ⟨fun h => by rw [← hswap f, h, hswap], fun h => by rw [h]⟩
    obtain ⟨a, ha⟩ := hk (fun f => if f = e then 1 else if f = swap e then -1 else 0) (by
      intro f
      by_cases h1 : f = e
      · subst h1
        simp [hne f]
      · by_cases h2 : f = swap e
        · subst h2
          simp [hswap, hne e]
        · simp [hswape, hswape', h1, h2])
    let R : V → V → Prop := fun x y => ∃ f, f ≠ e ∧ f ≠ swap e ∧ src f = x ∧ tgt f = y
    have hRsymm : ∀ x y, R x y → R y x := by
      rintro x y ⟨f, h1, h2, h3, h4⟩
      exact ⟨swap f, fun h => h2 ((hswape f).mp h), fun h => h1 ((hswape' f).mp h),
        (hsrc f).trans h4, (htgt f).trans h3⟩
    have hconst : ∀ x y, Relation.ReflTransGen R x y → a x = a y := by
      intro x y h
      induction h with
      | refl => rfl
      | tail _ hyz ih =>
        obtain ⟨f, h1, h2, h3, h4⟩ := hyz
        have h := ha f
        rw [if_neg h1, if_neg h2, sub_eq_zero, h3, h4] at h
        exact ih.trans h
    refine ⟨fun v => if Relation.ReflTransGen R (src e) v then 1 else 0, ?_, ?_⟩
    · have htg : ¬ Relation.ReflTransGen R (src e) (tgt e) := by
        intro h
        have h1 := ha e
        rw [if_pos rfl, hconst _ _ h, sub_self] at h1
        exact zero_ne_one h1
      simp only [if_pos Relation.ReflTransGen.refl, if_neg htg, sub_zero]
    · intro f h1 h2
      have hf : R (src f) (tgt f) := ⟨f, h1, h2, rfl, rfl⟩
      have : Relation.ReflTransGen R (src e) (src f) ↔ Relation.ReflTransGen R (src e) (tgt f) :=
        ⟨fun h => h.tail hf, fun h => h.tail (hRsymm _ _ hf)⟩
      simp only [this]
  choose χ hχ1 hχ0 using hsep
  let idx := Fintype.equivFin W
  let reps : Finset W := Finset.univ.filter (fun e => idx e < idx (swap e))
  refine ⟨fun v => ∑ e ∈ reps, b e * χ e v, fun w => ?_⟩
  have hmem : ∀ e, e ∈ reps ↔ idx e < idx (swap e) := fun e => by simp [reps]
  obtain ⟨e0, he0, hor⟩ : ∃ e0 ∈ reps, w = e0 ∨ w = swap e0 := by
    rcases lt_trichotomy (idx w) (idx (swap w)) with h | h | h
    · exact ⟨w, (hmem w).mpr h, Or.inl rfl⟩
    · exact absurd (idx.injective h).symm (hne w)
    · exact ⟨swap w, (hmem _).mpr (by rwa [hswap]), Or.inr (hswap w).symm⟩
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem e0 he0]
  · rcases hor with rfl | rfl
    · rw [← mul_sub, hχ1, mul_one]
    · rw [hsrc, htgt, ← mul_sub, hb, ← neg_sub (χ e0 (src e0)), hχ1, mul_neg, mul_one]
  · intro e he hee
    have h1 : w ≠ e := by
      rintro rfl
      rcases hor with h | h
      · exact hee h
      · have h3 := (hmem _).mp he0
        have h4 := (hmem _).mp he
        rw [h, hswap] at h4
        exact lt_asymm h3 h4
    have h2 : w ≠ swap e := by
      intro h
      rcases hor with h' | h'
      · have h3 := (hmem _).mp he0
        have h4 := (hmem _).mp he
        rw [← h', h, hswap] at h3
        exact lt_asymm h3 h4
      · have : swap (swap e) = swap (swap e0) := by rw [← h, ← h']
        rw [hswap, hswap] at this
        exact hee this
    rw [hχ0 e w h1 h2, sub_self]

end HodgeAtoms.Stack
