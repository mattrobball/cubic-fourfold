module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.quotient_stack_over
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.Group

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/- The quotient API is phrased multiplicatively, while TauCeti supplies the
   additive group object on the total space. This adapter uses the group laws
   from the library provider. -/
@[instance_reducible]
def totalSpaceGrpObj {U : Scheme.{u}} (F : FiniteLocallyFreeSheaf U) :
    GrpObj ((totalSpaceAddGrp U).obj F).X :=
  let G := ((totalSpaceAddGrp U).obj F).X
  letI : AddGrpObj G := addGrpObjTotalSpaceScheme F
  { one := AddMonObj.zero
    mul := AddMonObj.add
    inv := AddGrpObj.neg
    one_mul := AddMonObj.zero_add G
    mul_one := AddMonObj.add_zero G
    mul_assoc := AddMonObj.add_assoc G
    left_inv := AddGrpObj.left_neg G
    right_inv := AddGrpObj.right_neg G }

/-- The total space of `F₀` as a group object, together with its action on the total space of
`F₁` by translation through the map induced by `d`. Bundling both spaces retains the group
and action instances used by the quotient construction. -/
def vectorBundleTranslationAction {U : Scheme.{u}} {F₀ F₁ : FiniteLocallyFreeSheaf U}
    (d : F₀ ⟶ F₁) :
    Σ G : Grp (Over U), Mod (Over U) G.X :=
  let G := ((totalSpaceAddGrp U).obj F₀).X
  let V := ((totalSpaceAddGrp U).obj F₁).X
  letI : AddGrpObj G := addGrpObjTotalSpaceScheme F₀
  letI : AddGrpObj V := addGrpObjTotalSpaceScheme F₁
  let map : G ⟶ V := ((totalSpaceAddGrp U).map d).hom.hom
  letI : IsAddMonHom map := isAddMonHom_totalSpaceScheme_map d
  letI : AddModObj V V := AddModObj.regular V
  letI : AddModObj G V := AddMod.scalarRestriction map V
  letI : GrpObj G := totalSpaceGrpObj F₀
  ⟨⟨G⟩, { X := V
          mod := { smul := AddModObj.vadd
                   one_smul := AddModObj.zero_vadd V
                   mul_smul := AddModObj.add_vadd V } }⟩

/-- The geometric quotient of the total space of `F₁`, representing sections of
`F₁`, by the total space of `F₀`, representing sections of `F₀`, acting by
translations through the map induced by `d`: the quotient stack
`[V(F₁)/V(F₀)]` over `U`. -/
@[blueprint "vector_bundle_translation_quotient"]
def vectorBundleTranslationQuotient {U : Scheme.{u}} {F₀ F₁ : FiniteLocallyFreeSheaf U}
    (d : F₀ ⟶ F₁) : StackOver U := by
  let action := vectorBundleTranslationAction d
  letI : IsAffineHom action.1.X.hom := ((totalSpaceScheme U).obj F₀).prop
  exact quotientStackOver action.1.X action.2.X

end HodgeAtoms.Stack
