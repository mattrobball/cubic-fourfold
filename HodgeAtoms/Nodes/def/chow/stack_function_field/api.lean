module

public import HodgeAtoms.Nodes.«def».chow.stack_function_field
import all HodgeAtoms.Nodes.«def».chow.stack_function_field

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A family of sections belongs to the stack function field exactly when it is compatible
with pullback along the maps between its test objects. -/
theorem mem_functionField_iff (X : StackInGroupoids.{u}) (ξ : StackPoints X)
    (s : ∀ a : {a : (T : Scheme.{u}) × X.toSchPseudofunctor.obj (.mk (op T)) //
      IsReduced a.1 ∧ ∀ t : a.1, StackPoints.ofObj a.2 t = ξ}, Γ(a.1.1, ⊤)) :
    s ∈ functionField X ξ ↔
      ∀ a b : {a : (T : Scheme.{u}) × X.toSchPseudofunctor.obj (.mk (op T)) //
      IsReduced a.1 ∧ ∀ t : a.1, StackPoints.ofObj a.2 t = ξ}, ∀ g : b.1.1 ⟶ a.1.1,
    Nonempty (b.1.2 ≅ (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj a.1.2) →
      s b = g.appTop (s a) := by
  unfold functionField
  rfl

end HodgeAtoms.Stack
