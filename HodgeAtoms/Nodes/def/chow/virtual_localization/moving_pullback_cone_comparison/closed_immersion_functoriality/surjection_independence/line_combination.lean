module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module

/-!
# The point with parameter `t` on the line joining two sections of a bundle
-/

public section

set_option autoImplicit false

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The section `(1 - t) s₀ + t s₁` of a bundle at a test point, for a function `t` on the scheme of the
test point and two sections `s₀`, `s₁`. -/
noncomputable def lineCombination {X : StackInGroupoids.{u}} (N : StackFiniteLocallyFreeModule X)
    (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) (t : Γ(x.base, ⊤))
    (s₀ s₁ : (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj (op x)) :
    (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj (op x) :=
  let R := (TauCeti.SheafOfModules.ringCatSheaf (StackBigFlatSite.structureSheaf
    X.toSchPseudofunctor X.isGroupoid)).obj.obj (op x)
  let a₀ : N.carrier.val.obj (op x) := s₀
  let a₁ : N.carrier.val.obj (op x) := s₁
  ((show R from (1 - t : Γ(x.base, ⊤))) • a₀ + (show R from t) • a₁ : N.carrier.val.obj (op x))

end HodgeAtoms.Stack
