module

public meta import HodgeAtoms.Blueprint.Attr
public import Init.Core
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.Order.Max
import Mathlib.Topology.Sheaves.Presheaf

public section

namespace HodgeAtoms.Stack

universe u

/-- The predicate that components 3, 4, 5 and 9 extend to one full tuple satisfying
`P`, together with mere existence of a certified projection. -/
def project9Spec
    {α₁ : Type u} {α₂ : α₁ → Type u} {α₃ : Type u} {α₄ : Type u} {α₅ : Type u}
    {α₆ : Type u} {α₇ : α₃ → α₅ → Type u} {α₈ : α₃ → α₆ → Type u} {α₉ : α₃ → Type u}
    {P : ∀ (a₁ : α₁), α₂ a₁ → ∀ (a₃ : α₃), α₄ → ∀ (a₅ : α₅) (a₆ : α₆),
        α₇ a₃ a₅ → α₈ a₃ a₆ → α₉ a₃ → Prop}
    (h : ∃ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉, P a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉) :
    let D := Σ' (a₃ : α₃) (_ : α₄) (_ : α₅), α₉ a₃
    Σ' spec : D → Prop, Nonempty { d : D // spec d } :=
  let spec (d : Σ' (a₃ : α₃) (_ : α₄) (_ : α₅), α₉ a₃) : Prop :=
    ∃ a₁ a₂ a₆ a₇ a₈, P a₁ a₂ d.1 d.2.1 d.2.2.1 a₆ a₇ a₈ d.2.2.2
  have hex : Nonempty {d // spec d} := by
    obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, hp⟩ := h
    exact ⟨⟨⟨a₃, a₄, a₅, a₉⟩, ⟨a₁, a₂, a₆, a₇, a₈, hp⟩⟩⟩
  ⟨spec, hex⟩

/-- The predicate that components 3, 4, 5 and 9 extend to one full sevenfold tuple
satisfying `P`, together with mere existence of a certified projection. -/
def project7Spec
    {α₃ : Type u} {α₄ : Type u} {α₅ : Type u}
    {α₆ : Type u} {α₇ : α₃ → α₅ → Type u} {α₈ : α₃ → α₆ → Type u} {α₉ : α₃ → Type u}
    {P : ∀ (a₃ : α₃), α₄ → ∀ (a₅ : α₅) (a₆ : α₆),
        α₇ a₃ a₅ → α₈ a₃ a₆ → α₉ a₃ → Prop}
    (h : ∃ a₃ a₄ a₅ a₆ a₇ a₈ a₉, P a₃ a₄ a₅ a₆ a₇ a₈ a₉) :
    let D := Σ' (a₃ : α₃) (_ : α₄) (_ : α₅), α₉ a₃
    Σ' spec : D → Prop, Nonempty { d : D // spec d } :=
  let spec (d : Σ' (a₃ : α₃) (_ : α₄) (_ : α₅), α₉ a₃) : Prop :=
    ∃ a₆ a₇ a₈, P d.1 d.2.1 d.2.2.1 a₆ a₇ a₈ d.2.2.2
  have hex : Nonempty {d // spec d} := by
    obtain ⟨a₃, a₄, a₅, a₆, a₇, a₈, a₉, hp⟩ := h
    exact ⟨⟨⟨a₃, a₄, a₅, a₉⟩, ⟨a₆, a₇, a₈, hp⟩⟩⟩
  ⟨spec, hex⟩

end HodgeAtoms.Stack

end

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Repackage a ninefold existential as a predicate on the four selected components
and one choice satisfying it. The predicate still requires the other five witnesses
and the entire original conclusion. -/
def choose9Project
    {α₁ : Type u} {α₂ : α₁ → Type u} {α₃ : Type u} {α₄ : Type u} {α₅ : Type u}
    {α₆ : Type u} {α₇ : α₃ → α₅ → Type u} {α₈ : α₃ → α₆ → Type u} {α₉ : α₃ → Type u}
    {P : ∀ (a₁ : α₁), α₂ a₁ → ∀ (a₃ : α₃), α₄ → ∀ (a₅ : α₅) (a₆ : α₆),
        α₇ a₃ a₅ → α₈ a₃ a₆ → α₉ a₃ → Prop}
    (h : ∃ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉, P a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉) :
    let D := Σ' (a₃ : α₃) (_ : α₄) (_ : α₅), α₉ a₃
    Σ spec : D → Prop, { d : D // spec d } :=
  let projected := project9Spec h
  ⟨projected.1, Classical.choice projected.2⟩


end HodgeAtoms.Stack
