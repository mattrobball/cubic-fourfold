module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.hom

/-!
# The fibre category of the quotient stack `[P/G]` over an object of `Sch/S`
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

universe u

namespace HodgeAtoms.Stack

/-- The fibre category of `[P/G]` over `T` in `Over S`: morphisms are `QuotientStackHom`,
identities and composition those of the total spaces in `Over S`. -/
@[blueprint "def.stack_layer.quotient_stack.category"]
instance quotientStackCategory {S : Scheme.{u}} (G P T : Over S) [GrpObj G] [ModObj G P] :
    Category (QuotientStackObj G P T) where
  Hom := QuotientStackHom
  id x :=
    { u := 𝟙 x.E
      overT := by simp
      isIso := inferInstance
      equivariant := inferInstance
      commutes := by simp }
  comp f g :=
    { u := f.u ≫ g.u
      overT := by rw [Category.assoc, g.overT, f.overT]
      isIso := inferInstance
      equivariant := inferInstance
      commutes := by rw [Category.assoc, g.commutes, f.commutes] }
  id_comp _ := QuotientStackHom.ext (by simp)
  comp_id _ := QuotientStackHom.ext (by simp)
  assoc _ _ _ := QuotientStackHom.ext (by simp)

end HodgeAtoms.Stack
