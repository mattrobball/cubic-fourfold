module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators

public section

namespace HodgeAtoms.Stack

/-- Partition a finite sum by the complete fibres over selected distinct
images, when every term outside those fibres vanishes. -/
theorem regularSpecialization_strictPartition {X Y I : Type*} [Fintype I]
    (p : X → Y) (i : I → Y) (hi : Function.Injective i)
    (S : Finset X) (f : S → ℤ) (g : I → ℤ)
    [∀ a, Fintype {y : X // p y = i a}]
    (sel : ∀ a, {y : X // p y = i a} → S)
    (hsel : ∀ a y, (sel a y).val = y.val)
    (ho : ∀ y : S, p y.val ∉ Set.range i → f y = 0)
    (hf : ∀ a, ∑ y, f (sel a y) = g a) : ∑ y, f y = ∑ a, g a := by
  classical
  let T := Finset.univ.filter (fun y : S => p y.val ∈ Set.range i)
  have hs : ∑ y ∈ T, f y = ∑ y, f y := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro y hy hn
    exact ho y (fun h => hn (Finset.mem_filter.mpr ⟨hy, h⟩))
  let F : (Σ a, {y : X // p y = i a}) → S := fun z => sel z.1 z.2
  have hg : ∑ z, f (F z) = ∑ a, g a := by
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl (fun a _ => hf a)
  rw [← hs, ← hg]
  symm
  refine Finset.sum_bij (fun z _ => F z) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨a, y⟩ _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ?_⟩
    change i a = p (sel a y).val
    rw [hsel, y.property]
  · rintro ⟨a, y⟩ _ ⟨b, z⟩ _ he
    have e := congrArg Subtype.val he
    change (sel a y).val = (sel b z).val at e
    rw [hsel, hsel] at e
    have hab := hi (y.property.symm.trans ((congrArg p e).trans z.property))
    subst b
    have : y = z := Subtype.ext e
    subst z
    rfl
  · intro y hy
    obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hy).2
    exact ⟨⟨a, y.val, ha.symm⟩, Finset.mem_univ _, Subtype.ext (hsel a ⟨y.val, ha.symm⟩)⟩

end HodgeAtoms.Stack
