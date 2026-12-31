module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Groupoid

public section

open CategoryTheory

namespace HodgeAtoms.Stack

/-- An arrow in a groupoid, as an isomorphism. -/
@[blueprint "grpdIso"]
noncomputable def grpdIso (M : Type*) [Category* M] [IsGroupoid M] {x y : M} (f : x ⟶ y) :
    x ≅ y :=
  @asIso _ _ _ _ f (IsGroupoid.all_isIso f)

end HodgeAtoms.Stack
