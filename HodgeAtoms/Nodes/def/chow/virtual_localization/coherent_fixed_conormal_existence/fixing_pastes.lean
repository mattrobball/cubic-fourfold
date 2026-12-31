module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.action_squares_cartesian

/-!
# Compatibility of a fixing cell with the unit and with the multiplication

For a map `i : F ⟶ X` whose source has the trivial action, a fixing cell is a 2-cell
`pr ≫ i ≅ (1 × i) ≫ act`. This file names its pastings with the unit square, the multiplication
square and the action square, and the two compatibilities built from them.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

variable {S : Scheme.{u}} (G : Grp (Over S)) {F X : FppfSliceStack S}
  (i : StackOver.Hom (OnBase F) (OnBase X))
  (act : StackInGroupoids.Hom (groupSchemeActionProduct G.X (OnBase X)).X (OnBase X).X)
  (hOver : Pseudofunctor.StrongTrans.vcomp act (OnBase X).toBase =
    (groupSchemeActionProduct G.X (OnBase X)).toBase)
  (fix : Cell((groupSchemeActionProduct G.X (OnBase F)).X, (OnBase X).X;
    (groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).vcomp i.left,
    (groupSchemeActionProductMap G.X i).left.vcomp act))

/-- The pasting of a fixing cell with the square of the unit sections. -/
abbrev unitPaste :
    Cell((OnBase F).X, (OnBase X).X;
      ((trivialDmStackGroupAction G F).unitMap.vcomp
        (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))).vcomp i.left,
      i.left.vcomp ((trivialDmStackGroupAction G X).unitMap.vcomp act)) :=
  pasteSquareCells fix (unitProductSquareCell G i)

/-- The pasting of a fixing cell with the square of the multiplication maps. -/
abbrev mulPaste :
    Cell(tripDom (S := S) (G := G.X) (OnBase F).toBase, (OnBase X).X;
      ((trivialDmStackGroupAction G F).mulWhisker.vcomp
        (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))).vcomp i.left,
      (tripActionProductMap G i).vcomp ((trivialDmStackGroupAction G X).mulWhisker.vcomp act)) :=
  pasteSquareCells fix (mulProductSquareCell G i)

/-- The pasting of a fixing cell with the square of the maps `(g₁, g₂, x) ↦ (g₁, g₂ x)`. -/
abbrev actionWhiskerPaste :
    Cell(tripDom (S := S) (G := G.X) (OnBase F).toBase, (OnBase X).X;
      (((trivialDmStackGroupAction G F).assoc.vcomp
        (trivialDmStackGroupAction G F).actWhisker).vcomp
        (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))).vcomp i.left,
      (tripActionProductMap G i).vcomp ((coherentActionWhiskerMap G act hOver).vcomp act)) :=
  pasteSquareCells fix (actionWhiskerProductSquareCell G i act hOver fix)

/-- For the trivial action, multiplying and projecting is acting and projecting. -/
theorem trivialAction_actWhisker_eq_mulWhisker (F : FppfSliceStack S) :
    ((trivialDmStackGroupAction G F).assoc.vcomp (trivialDmStackGroupAction G F).actWhisker).vcomp
        (groupSchemeActionProjectionPseudofunctor G.X (OnBase F)) =
      (trivialDmStackGroupAction G F).mulWhisker.vcomp
        (groupSchemeActionProjectionPseudofunctor G.X (OnBase F)) :=
  (trivialAction_actWhisker_snd G F).trans
    ((trivialDmStackGroupAction G F).mulWhisker_snd.trans
      (trivialDmStackGroupAction G F).faceDrop_snd.symm).symm

/-- A fixing cell agrees with the identity cell along the unit, for the unit cell `ηa` of the action
on `X`. -/
abbrev IsFixingUnitCompatible
    (ηa : Cell((OnBase X).X, (OnBase X).X; (trivialDmStackGroupAction G X).unitMap.vcomp act,
      Pseudofunctor.StrongTrans.id (OnBase X).X.toSchPseudofunctor)) : Prop :=
  unitPaste G i (groupSchemeActionProjectionPseudofunctor G.X (OnBase X))
        (actionProductProjectionCell G i) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i.left
        (eqToIso (trivialDmStackGroupAction G X).unitMap_snd) =
    unitPaste G i act fix ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i.left ηa

/-- A fixing cell is multiplicative, for the associativity cell `ηm` of the action on `X`. -/
abbrev IsFixingMulCompatible
    (ηm : Cell(tripDom (S := S) (G := G.X) (OnBase X).toBase, (OnBase X).X;
      (trivialDmStackGroupAction G X).mulWhisker.vcomp act,
      (coherentActionWhiskerMap G act hOver).vcomp act)) : Prop :=
  eqToIso (congrArg (fun k => k.vcomp i.left) (trivialAction_actWhisker_eq_mulWhisker G F)) ≪≫
      mulPaste G i act fix ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (tripActionProductMap G i) ηm =
    actionWhiskerPaste G i act hOver fix

end HodgeAtoms
