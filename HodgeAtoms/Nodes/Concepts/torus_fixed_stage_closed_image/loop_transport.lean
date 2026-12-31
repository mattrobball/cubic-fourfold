module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_vertical_fill
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel

public section

open CategoryTheory
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u v w z

variable {B : Type u} [Category.{v} B] {P : LocallyDiscrete B ⥤ᵖ Cat.{w, z}}
  [∀ b, IsGroupoid (P.obj b)] {a b c : Pseudofunctor.Grothendieck P}

/-- In a groupoid-valued Grothendieck construction, an arrow out of the source
factors uniquely through a given arrow over any specified base factorization. -/
theorem groth_existsUnique_factor (f : a ⟶ b) (g : a ⟶ c) (k : b.base ⟶ c.base)
    (h : f.base ≫ k = g.base) :
    ∃! v : b ⟶ c, v.base = k ∧ f ≫ v = g := by
  let d : Pseudofunctor.Grothendieck P :=
    ⟨c.base, (P.map k.toLoc).toFunctor.obj b.fiber⟩
  let l : b ⟶ d := ⟨k, 𝟙 _⟩
  have hl : (f ≫ l).base ≫ eqToHom (show d.base = c.base from rfl) = g.base := by
    rw [eqToHom_refl, Category.comp_id]
    exact h
  obtain ⟨w, ⟨hw, hfw⟩, _⟩ := groth_existsUnique_vertical (f ≫ l) g rfl hl
  have hk : (l ≫ w).base = k := by
    change k ≫ w.base = k
    rw [hw, eqToHom_refl, Category.comp_id]
  rw [Category.assoc] at hfw
  refine ⟨l ≫ w, ⟨hk, hfw⟩, ?_⟩
  rintro v ⟨hv, hfv⟩
  exact groth_cancel f v (l ≫ w) (hv.trans hk.symm) (hfv.trans hfw.symm)

/-- A diagram out of a fixed object can be completed functorially from chosen
arrows and compatible base maps. -/
theorem groth_restriction_arrows {I : Type*} [Category* I]
    (x : I → Pseudofunctor.Grothendieck P) (r : ∀ i, a ⟶ x i)
    (k : ∀ ⦃i j⦄, (i ⟶ j) → ((x i).base ⟶ (x j).base))
    (hr : ∀ ⦃i j⦄ (h : i ⟶ j), (r i).base ≫ k h = (r j).base)
    (hid : ∀ i, k (𝟙 i) = 𝟙 _)
    (hcomp : ∀ ⦃i j l⦄ (h : i ⟶ j) (g : j ⟶ l), k (h ≫ g) = k h ≫ k g) :
    ∃ m : ∀ ⦃i j⦄, (i ⟶ j) → (x i ⟶ x j),
      (∀ ⦃i j⦄ (h : i ⟶ j), (m h).base = k h ∧ r i ≫ m h = r j) ∧
      (∀ i, m (𝟙 i) = 𝟙 _) ∧
      ∀ ⦃i j l⦄ (h : i ⟶ j) (g : j ⟶ l), m (h ≫ g) = m h ≫ m g := by
  have hex (i j : I) (h : i ⟶ j) :=
    groth_existsUnique_factor (r i) (r j) (k h) (hr h)
  choose m hm hu using hex
  refine ⟨fun {_ _} h => m _ _ h, fun {_ _} h => hm _ _ h, ?_, ?_⟩
  · intro i
    exact (hu i i (𝟙 i) (𝟙 _) ⟨(hid i).symm, Category.comp_id _⟩).symm
  · intro i j l h g
    symm
    apply hu i l (h ≫ g)
    constructor
    · exact (congrArg₂ (· ≫ ·) (hm i j h).1 (hm j l g).1).trans (hcomp h g).symm
    · rw [← Category.assoc, (hm i j h).2, (hm j l g).2]

end HodgeAtoms.Stack
