module

public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_section
import all HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_section
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_section_germ_relation

public section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.rationalSection

universe u v

variable {X : StackInGroupoids.{u}}
  {F : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)}

/-- The rational section represented by a section on a dense open. -/
def mk (r : rationalSectionRepresentative X F) : rationalSection X F :=
  Quot.mk (rationalSectionGermRelation X F) r

/-- Representatives that agree on a common dense open give the same rational section. -/
theorem sound {a b : rationalSectionRepresentative X F}
    (h : rationalSectionGermRelation X F a b) : mk a = mk b :=
  Quot.sound h

/-- Equality of rational sections is the equivalence closure of dense-open agreement. -/
theorem mk_eq_mk {a b : rationalSectionRepresentative X F} :
    mk a = mk b ↔ Relation.EqvGen (rationalSectionGermRelation X F) a b :=
  Quot.eq

/-- To prove a property of a rational section, it suffices to prove it for each representative. -/
@[elab_as_elim]
theorem inductionOn {motive : rationalSection X F → Prop} (s : rationalSection X F)
    (h : ∀ a, motive (mk a)) : motive s :=
  Quot.inductionOn s h

/-- A function on representatives that respects dense-open agreement descends to germs. -/
def lift {β : Sort v} (f : rationalSectionRepresentative X F → β)
    (h : ∀ a b, rationalSectionGermRelation X F a b → f a = f b) :
    rationalSection X F → β :=
  Quot.lift f h

/-- The descended function evaluates on a germ by applying the original function to its
representative. -/
@[simp]
theorem lift_mk {β : Sort v} (f : rationalSectionRepresentative X F → β)
    (h : ∀ a b, rationalSectionGermRelation X F a b → f a = f b)
    (a : rationalSectionRepresentative X F) : lift f h (mk a) = f a :=
  (rfl)

/-- Evaluate a descended function at a rational section. -/
def liftOn {β : Sort v} (s : rationalSection X F) (f : rationalSectionRepresentative X F → β)
    (h : ∀ a b, rationalSectionGermRelation X F a b → f a = f b) : β :=
  lift f h s

/-- Evaluation at the germ of a representative agrees with evaluation at the representative. -/
@[simp]
theorem liftOn_mk {β : Sort v} (a : rationalSectionRepresentative X F)
    (f : rationalSectionRepresentative X F → β)
    (h : ∀ a b, rationalSectionGermRelation X F a b → f a = f b) :
    liftOn (mk a) f h = f a :=
  lift_mk f h a

end HodgeAtoms.Stack.rationalSection
