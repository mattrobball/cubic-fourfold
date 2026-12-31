module
public import Mathlib.CategoryTheory.Category.Basic
public section
open CategoryTheory
namespace HodgeAtoms
universe v

/-- A commutative triangle remains commutative when all three vertices and arrows are identified. -/
theorem markedCompTransport {C : Type*} [Category.{v} C] {x y z x' y' z' : C}
    (f : x ⟶ y) (g : y ⟶ z) (h : x ⟶ z)
    (f' : x' ⟶ y') (g' : y' ⟶ z') (h' : x' ⟶ z')
    (ex : x = x') (ey : y = y') (ez : z = z')
    (ef : HEq f f') (eg : HEq g g') (eh : HEq h h')
    (w : f ≫ g = h) : f' ≫ g' = h' := by
  subst x' y' z'
  rwa [← eq_of_heq ef, ← eq_of_heq eg, ← eq_of_heq eh]

/-- Transport a factorization through three consecutive arrows along endpoint identifications. -/
theorem markedTripleTransport {C : Type*} [Category.{v} C] {x y z u x' y' z' u' : C}
    (f : x ⟶ y) (g : y ⟶ z) (i : z ⟶ u) (h : x ⟶ u)
    (f' : x' ⟶ y') (g' : y' ⟶ z') (i' : z' ⟶ u') (h' : x' ⟶ u')
    (ex : x = x') (ey : y = y') (ez : z = z') (eu : u = u')
    (ef : HEq f f') (eg : HEq g g') (ei : HEq i i') (eh : HEq h h')
    (w : f ≫ g ≫ i = h) : f' ≫ g' ≫ i' = h' := by
  subst x' y' z' u'
  rwa [← eq_of_heq ef, ← eq_of_heq eg, ← eq_of_heq ei, ← eq_of_heq eh]
end HodgeAtoms
