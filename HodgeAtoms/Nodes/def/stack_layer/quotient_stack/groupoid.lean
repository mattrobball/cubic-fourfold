module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.category

/-!
# The fibre of the quotient stack `[P/G]` over an object of `Sch/S` is a groupoid
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

universe u

namespace HodgeAtoms.Stack

/-- The fibre of `[P/G]` over `T` in `Over S` is a groupoid: the inverse of a morphism is the
inverse of its underlying isomorphism of total spaces. -/
@[blueprint "def.stack_layer.quotient_stack.groupoid"]
instance quotientStackGroupoid {S : Scheme.{u}} (G P T : Over S) [GrpObj G] [ModObj G P] :
    Groupoid (QuotientStackObj G P T) where
  toCategory := quotientStackCategory G P T
  inv f :=
    { u := CategoryTheory.inv f.u
      overT := by
        apply (cancel_epi f.u).1
        simp [f.overT]
      isIso := inferInstance
      commutes := by
        apply (cancel_epi f.u).1
        simp [f.commutes]
      equivariant := by
        change IsModHom G (asIso f.u).inv
        let : IsModHom G (asIso f.u).hom := f.equivariant
        exact CategoryTheory.instIsModHomInvOfHom G (asIso f.u) }
  inv_comp f := QuotientStackHom.ext (IsIso.inv_hom_id f.u)
  comp_inv f := QuotientStackHom.ext (IsIso.hom_inv_id f.u)

end HodgeAtoms.Stack
