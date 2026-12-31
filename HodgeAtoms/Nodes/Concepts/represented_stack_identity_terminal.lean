module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import TauCeti.CategoryTheory.Sites.Descent.Discrete

public noncomputable section

open CategoryTheory Limits Opposite
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u v

/-- The identity element of a representable presheaf is terminal in its
total category, and its universal arrows project to the represented points. -/
@[blueprint "represented_stack_identity_terminal"]
def representedStackIdentityTerminal {C : Type u} [Category.{v} C] (B : C) :
    let D := CategoryTheory.Pseudofunctor.ofPresheaf.{v + 1} (yoneda.obj B)
    let pt : D.CoGrothendieck := ⟨B, ⟨⟨𝟙 B⟩⟩⟩
    {h : IsTerminal pt // ∀ x, (h.from x).base = (x.fiber.down.as : x.base ⟶ B)} := by
  intro D pt
  let k (x : D.CoGrothendieck) : x ⟶ pt :=
    ⟨x.fiber.down.as, Discrete.eqToHom (Category.comp_id x.fiber.down.as).symm⟩
  have uniq (x : D.CoGrothendieck) (f : x ⟶ pt) : f = k x := by
    have h : x.fiber.down.as = f.base ≫ 𝟙 B := Discrete.eq_of_hom f.fiber
    have b : f.base = (k x).base := (Category.comp_id _).symm.trans h.symm
    exact Pseudofunctor.CoGrothendieck.Hom.ext f (k x) b Discrete.hom_eq
  let h := IsTerminal.ofUniqueHom k uniq
  exact ⟨h, fun x => congrArg Pseudofunctor.CoGrothendieck.Hom.base (uniq x (h.from x))⟩

end HodgeAtoms.Stack
