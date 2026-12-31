module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.etale_square_pasting

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- Two 2-cells between morphisms of stacks that agree at every object of every fibre are equal. -/
theorem strongTrans_iso_ext {A B : StackInGroupoids.{u}}
    {f g : StackInGroupoids.Hom A B}
    (α β : Cell(A, B; f, g))
    (h : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : A.toSchPseudofunctor.obj V),
      ((α.hom.as.app V).toNatTrans).app k = ((β.hom.as.app V).toNatTrans).app k) :
    α = β := by
  apply Iso.ext
  ext V k
  exact h V k

/-- The comparison `pr ≫ i ≅ (1 × i) ≫ pr` of the second projections of the action products. -/
abbrev actionProductProjectionCell {S : Scheme.{u}} (G : Grp (Over S)) {F X : FppfSliceStack S}
    (i : StackOver.Hom (OnBase F) (OnBase X)) :
    Cell((groupSchemeActionProduct G.X (OnBase F)).X, (OnBase X).X;
      (groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).vcomp i.left,
      (groupSchemeActionProductMap G.X i).left.vcomp
        (groupSchemeActionProjectionPseudofunctor G.X (OnBase X))) :=
  eqToIso (groupSchemeActionProductMap_projections G.X i).2.symm

/-! ### The unit square -/

/-- The outer cell of the unit square: `(e ≫ pr) ≫ i ≅ i ≫ (e ≫ pr)`, the identity of `i`. -/
def unitOuterCell {S : Scheme.{u}} (G : Grp (Over S)) {F X : FppfSliceStack S}
    (i : StackOver.Hom (OnBase F) (OnBase X)) :
    Cell((OnBase F).X, (OnBase X).X;
      ((trivialDmStackGroupAction G F).unitMap.vcomp
        (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))).vcomp i.left,
      i.left.vcomp ((trivialDmStackGroupAction G X).unitMap.vcomp
        (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)))) :=
  bicategorySndCell (B := SchPseudofunctor.{u}) (trivialDmStackGroupAction G F).unitMap_snd
    (Pseudofunctor.StrongTrans.leftUnitor i.left ≪≫
      (Pseudofunctor.StrongTrans.rightUnitor i.left).symm)
    (trivialDmStackGroupAction G X).unitMap_snd

private def unitFstCell {S : Scheme.{u}} (G : Grp (Over S)) {F X : FppfSliceStack S}
    (i : StackOver.Hom (OnBase F) (OnBase X)) :
    Cell((OnBase F).X, schemeStack G.X.left;
      ((trivialDmStackGroupAction G F).unitMap.vcomp (groupSchemeActionProductMap G.X i).left).vcomp
        (actFst (S := S) (G := G.X) (OnBase X).toBase),
      (i.left.vcomp (trivialDmStackGroupAction G X).unitMap).vcomp
        (actFst (S := S) (G := G.X) (OnBase X).toBase)) :=
  bicategoryFstCell (B := SchPseudofunctor.{u})
    (groupSchemeActionProductMap_projections G.X i).1 (trivialDmStackGroupAction G F).unitMap_fst
    (eqToIso i.w) (eqToIso (trivialDmStackGroupAction G X).unitMap_fst)

/-- The square `e ≫ (1 × i) ≅ i ≫ e` of the unit sections. -/
def unitProductSquareCell {S : Scheme.{u}} (G : Grp (Over S)) {F X : FppfSliceStack S}
    (i : StackOver.Hom (OnBase F) (OnBase X)) :
    Cell((OnBase F).X, (groupSchemeActionProduct G.X (OnBase X)).X;
      (trivialDmStackGroupAction G F).unitMap.vcomp (groupSchemeActionProductMap G.X i).left,
      i.left.vcomp (trivialDmStackGroupAction G X).unitMap) :=
  twoFibreProductHomIso (groupToBase (S := S) (G := G.X)) (OnBase X).toBase (unitFstCell G i)
    (bicategoryUnpaste (B := SchPseudofunctor.{u}) (actionProductProjectionCell G i)
      (unitOuterCell G i))

/-- Pasting the unit square with the projection square gives the outer cell of the unit square. -/
theorem pasteSquareCells_unit {S : Scheme.{u}} (G : Grp (Over S)) {F X : FppfSliceStack S}
    (i : StackOver.Hom (OnBase F) (OnBase X)) :
    pasteSquareCells (actionProductProjectionCell G i) (unitProductSquareCell G i) =
      unitOuterCell G i :=
  bicategoryPaste_of_whiskerRight_eq (B := SchPseudofunctor.{u}) (actionProductProjectionCell G i)
    (unitProductSquareCell G i) (unitOuterCell G i)
    (twoFibreProductHomIso_whiskerRight_snd (groupToBase (S := S) (G := G.X)) (OnBase X).toBase
      (unitFstCell G i) _)

/-! ### The multiplication square -/

/-- The outer cell of the multiplication square: it is `i` on the last factor. -/
def mulOuterCell {S : Scheme.{u}} (G : Grp (Over S)) {F X : FppfSliceStack S}
    (i : StackOver.Hom (OnBase F) (OnBase X)) :
    Cell(tripDom (S := S) (G := G.X) (OnBase F).toBase, (OnBase X).X;
      ((trivialDmStackGroupAction G F).mulWhisker.vcomp
        (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))).vcomp i.left,
      (tripActionProductMap G i).vcomp ((trivialDmStackGroupAction G X).mulWhisker.vcomp
        (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)))) :=
  bicategorySndCell (B := SchPseudofunctor.{u}) (trivialDmStackGroupAction G F).mulWhisker_snd
    (tripActionProductMap_sndIso G i).symm (trivialDmStackGroupAction G X).mulWhisker_snd

private def mulFstCell {S : Scheme.{u}} (G : Grp (Over S)) {F X : FppfSliceStack S}
    (i : StackOver.Hom (OnBase F) (OnBase X)) :
    Cell(tripDom (S := S) (G := G.X) (OnBase F).toBase, schemeStack G.X.left;
      ((trivialDmStackGroupAction G F).mulWhisker.vcomp (groupSchemeActionProductMap G.X i).left).vcomp
        (actFst (S := S) (G := G.X) (OnBase X).toBase),
      ((tripActionProductMap G i).vcomp (trivialDmStackGroupAction G X).mulWhisker).vcomp
        (actFst (S := S) (G := G.X) (OnBase X).toBase)) :=
  bicategoryFstCell (B := SchPseudofunctor.{u}) (q := (trivialDmStackGroupAction G F).mulStack)
    (groupSchemeActionProductMap_projections G.X i).1 (trivialDmStackGroupAction G F).mulWhisker_fst
    (tripActionProductMap_fstIso G i) (eqToIso (trivialDmStackGroupAction G X).mulWhisker_fst)

/-- The square of the multiplication maps over `1 × i`. -/
def mulProductSquareCell {S : Scheme.{u}} (G : Grp (Over S)) {F X : FppfSliceStack S}
    (i : StackOver.Hom (OnBase F) (OnBase X)) :
    Cell(tripDom (S := S) (G := G.X) (OnBase F).toBase,
      (groupSchemeActionProduct G.X (OnBase X)).X;
      (trivialDmStackGroupAction G F).mulWhisker.vcomp (groupSchemeActionProductMap G.X i).left,
      (tripActionProductMap G i).vcomp (trivialDmStackGroupAction G X).mulWhisker) :=
  twoFibreProductHomIso (groupToBase (S := S) (G := G.X)) (OnBase X).toBase (mulFstCell G i)
    (bicategoryUnpaste (B := SchPseudofunctor.{u}) (actionProductProjectionCell G i)
      (mulOuterCell G i))

/-- Pasting the multiplication square with the projection square gives the outer cell of the multiplication
square. -/
theorem pasteSquareCells_mul {S : Scheme.{u}} (G : Grp (Over S)) {F X : FppfSliceStack S}
    (i : StackOver.Hom (OnBase F) (OnBase X)) :
    pasteSquareCells (actionProductProjectionCell G i) (mulProductSquareCell G i) =
      mulOuterCell G i :=
  bicategoryPaste_of_whiskerRight_eq (B := SchPseudofunctor.{u}) (actionProductProjectionCell G i)
    (mulProductSquareCell G i) (mulOuterCell G i)
    (twoFibreProductHomIso_whiskerRight_snd (groupToBase (S := S) (G := G.X)) (OnBase X).toBase
      (mulFstCell G i) _)

/-! ### The projection-to-the-last-two-factors square -/

/-- The outer cell of the projection-to-the-last-two-factors square: it is `i` on the last factor. -/
def faceDropOuterCell {S : Scheme.{u}} (G : Grp (Over S)) {F X : FppfSliceStack S}
    (i : StackOver.Hom (OnBase F) (OnBase X)) :
    Cell(tripDom (S := S) (G := G.X) (OnBase F).toBase, (OnBase X).X;
      ((trivialDmStackGroupAction G F).faceDrop.vcomp
        (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))).vcomp i.left,
      (tripActionProductMap G i).vcomp ((trivialDmStackGroupAction G X).faceDrop.vcomp
        (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)))) :=
  bicategorySndCell (B := SchPseudofunctor.{u}) (trivialDmStackGroupAction G F).faceDrop_snd
    (tripActionProductMap_sndIso G i).symm (trivialDmStackGroupAction G X).faceDrop_snd

private def faceDropFstCell {S : Scheme.{u}} (G : Grp (Over S)) {F X : FppfSliceStack S}
    (i : StackOver.Hom (OnBase F) (OnBase X)) :
    Cell(tripDom (S := S) (G := G.X) (OnBase F).toBase, schemeStack G.X.left;
      ((trivialDmStackGroupAction G F).faceDrop.vcomp (groupSchemeActionProductMap G.X i).left).vcomp
        (actFst (S := S) (G := G.X) (OnBase X).toBase),
      ((tripActionProductMap G i).vcomp (trivialDmStackGroupAction G X).faceDrop).vcomp
        (actFst (S := S) (G := G.X) (OnBase X).toBase)) :=
  bicategoryFstCell (B := SchPseudofunctor.{u}) (q := gSqSnd (S := S) (G := G.X))
    (groupSchemeActionProductMap_projections G.X i).1 (trivialDmStackGroupAction G F).faceDrop_fst
    (tripActionProductMap_fstIso G i) (eqToIso (trivialDmStackGroupAction G X).faceDrop_fst)

/-- The square of the projection-to-the-last-two-factors maps over `1 × i`. -/
def faceDropProductSquareCell {S : Scheme.{u}} (G : Grp (Over S)) {F X : FppfSliceStack S}
    (i : StackOver.Hom (OnBase F) (OnBase X)) :
    Cell(tripDom (S := S) (G := G.X) (OnBase F).toBase,
      (groupSchemeActionProduct G.X (OnBase X)).X;
      (trivialDmStackGroupAction G F).faceDrop.vcomp (groupSchemeActionProductMap G.X i).left,
      (tripActionProductMap G i).vcomp (trivialDmStackGroupAction G X).faceDrop) :=
  twoFibreProductHomIso (groupToBase (S := S) (G := G.X)) (OnBase X).toBase (faceDropFstCell G i)
    (bicategoryUnpaste (B := SchPseudofunctor.{u}) (actionProductProjectionCell G i)
      (faceDropOuterCell G i))

/-- Pasting the projection-to-the-last-two-factors square with the projection square gives the outer cell of the projection-to-the-last-two-factors
square. -/
theorem pasteSquareCells_faceDrop {S : Scheme.{u}} (G : Grp (Over S)) {F X : FppfSliceStack S}
    (i : StackOver.Hom (OnBase F) (OnBase X)) :
    pasteSquareCells (actionProductProjectionCell G i) (faceDropProductSquareCell G i) =
      faceDropOuterCell G i :=
  bicategoryPaste_of_whiskerRight_eq (B := SchPseudofunctor.{u}) (actionProductProjectionCell G i)
    (faceDropProductSquareCell G i) (faceDropOuterCell G i)
    (twoFibreProductHomIso_whiskerRight_snd (groupToBase (S := S) (G := G.X)) (OnBase X).toBase
      (faceDropFstCell G i) _)

/-! ### The square of the action on the last two factors -/

/-- For the trivial action, acting on the last factor and projecting is projecting. -/
theorem trivialAction_actWhisker_snd {S : Scheme.{u}} (G : Grp (Over S)) (F : FppfSliceStack S) :
    ((trivialDmStackGroupAction G F).assoc.vcomp (trivialDmStackGroupAction G F).actWhisker).vcomp
        (groupSchemeActionProjectionPseudofunctor G.X (OnBase F)) =
      (trivialDmStackGroupAction G F).faceDrop.vcomp
        (groupSchemeActionProjectionPseudofunctor G.X (OnBase F)) := by
  simpa [trivialDmStackGroupAction_smul_eq_proj G F] using
    equivariantLinearization_hbq S G.X (trivialDmStackGroupAction G F)

/-- Acting on the last factor keeps the first group element. -/
theorem trivialAction_actWhisker_fst {S : Scheme.{u}} (G : Grp (Over S)) (F : FppfSliceStack S) :
    ((trivialDmStackGroupAction G F).assoc.vcomp (trivialDmStackGroupAction G F).actWhisker).vcomp
        (actFst (S := S) (G := G.X) (OnBase F).toBase) =
      (tripFst (S := S) (G := G.X) (OnBase F).toBase).vcomp (gSqFst (S := S) (G := G.X)) := by
  exact (strongTrans_vcomp_assoc _ _ _).trans
    ((congrArg (fun k => (trivialDmStackGroupAction G F).assoc.vcomp k)
      (trivialDmStackGroupAction G F).actWhisker_fst).trans (trivialDmStackGroupAction G F).assoc_fst)

section ActionWhisker

variable {S : Scheme.{u}} (G : Grp (Over S)) {F X : FppfSliceStack S}
    (i : StackOver.Hom (OnBase F) (OnBase X))
    (act : StackInGroupoids.Hom (groupSchemeActionProduct G.X (OnBase X)).X (OnBase X).X)
    (hOver : Pseudofunctor.StrongTrans.vcomp act (OnBase X).toBase =
      (groupSchemeActionProduct G.X (OnBase X)).toBase)
    (fix : Cell((groupSchemeActionProduct G.X (OnBase F)).X, (OnBase X).X;
      (groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).vcomp i.left,
      (groupSchemeActionProductMap G.X i).left.vcomp act))

/-- The pasting of a cell `pr ≫ i ≅ (1 × i) ≫ act` with the square of the projections to the last
two factors. -/
abbrev faceDropPaste :
    Cell(tripDom (S := S) (G := G.X) (OnBase F).toBase, (OnBase X).X;
      ((trivialDmStackGroupAction G F).faceDrop.vcomp
        (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))).vcomp i.left,
      (tripActionProductMap G i).vcomp ((trivialDmStackGroupAction G X).faceDrop.vcomp act)) :=
  pasteSquareCells fix (faceDropProductSquareCell G i)

/-- The outer cell of the action square: the pasting of `fix` with the projection to the last two
factors. -/
def actionWhiskerOuterCell :
    Cell(tripDom (S := S) (G := G.X) (OnBase F).toBase, (OnBase X).X;
      (((trivialDmStackGroupAction G F).assoc.vcomp
        (trivialDmStackGroupAction G F).actWhisker).vcomp
        (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))).vcomp i.left,
      (tripActionProductMap G i).vcomp ((coherentActionWhiskerMap G act hOver).vcomp
        (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)))) :=
  Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
      (eqToIso (trivialAction_actWhisker_snd G F)) i.left ≪≫
    faceDropPaste G i act fix ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (tripActionProductMap G i)
      (coherentActionWhiskerMap_sndIso G act hOver).symm

private def actionWhiskerFstCell :
    Cell(tripDom (S := S) (G := G.X) (OnBase F).toBase, schemeStack G.X.left;
      (((trivialDmStackGroupAction G F).assoc.vcomp
        (trivialDmStackGroupAction G F).actWhisker).vcomp
        (groupSchemeActionProductMap G.X i).left).vcomp
        (actFst (S := S) (G := G.X) (OnBase X).toBase),
      ((tripActionProductMap G i).vcomp (coherentActionWhiskerMap G act hOver)).vcomp
        (actFst (S := S) (G := G.X) (OnBase X).toBase)) :=
  bicategoryFstCell (B := SchPseudofunctor.{u}) (q := gSqFst (S := S) (G := G.X))
    (groupSchemeActionProductMap_projections G.X i).1 (trivialAction_actWhisker_fst G F)
    (tripActionProductMap_fstIso G i) (coherentActionWhiskerMap_fstIso G act hOver)

/-- The square of the maps `(g₁, g₂, x) ↦ (g₁, g₂ x)` over `1 × i`, for a map `i` whose source has
the trivial action, with equivariance cell `fix`. -/
def actionWhiskerProductSquareCell :
    Cell(tripDom (S := S) (G := G.X) (OnBase F).toBase,
      (groupSchemeActionProduct G.X (OnBase X)).X;
      ((trivialDmStackGroupAction G F).assoc.vcomp
        (trivialDmStackGroupAction G F).actWhisker).vcomp (groupSchemeActionProductMap G.X i).left,
      (tripActionProductMap G i).vcomp (coherentActionWhiskerMap G act hOver)) :=
  twoFibreProductHomIso (groupToBase (S := S) (G := G.X)) (OnBase X).toBase
    (actionWhiskerFstCell G i act hOver)
    (bicategoryUnpaste (B := SchPseudofunctor.{u}) (actionProductProjectionCell G i)
      (actionWhiskerOuterCell G i act hOver fix))

/-- Pasting the action square with the projection square gives the outer cell of the action
square. -/
theorem pasteSquareCells_actionWhisker :
    pasteSquareCells (actionProductProjectionCell G i)
        (actionWhiskerProductSquareCell G i act hOver fix) =
      actionWhiskerOuterCell G i act hOver fix :=
  bicategoryPaste_of_whiskerRight_eq (B := SchPseudofunctor.{u}) (actionProductProjectionCell G i)
    (actionWhiskerProductSquareCell G i act hOver fix) (actionWhiskerOuterCell G i act hOver fix)
    (twoFibreProductHomIso_whiskerRight_snd (groupToBase (S := S) (G := G.X)) (OnBase X).toBase
      (actionWhiskerFstCell G i act hOver) _)

/-- The projection square and the action square agree after the comparison of the two second
projections of `coherentActionWhiskerMap`. -/
theorem coherentAction_hbr_cell_eq :
    eqToIso (congrArg (fun k => k.vcomp i.left) (trivialAction_actWhisker_snd G F).symm) ≪≫
      pasteSquareCells (actionProductProjectionCell G i)
        (actionWhiskerProductSquareCell G i act hOver fix) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (tripActionProductMap G i)
        (coherentActionWhiskerMap_sndIso G act hOver) =
    faceDropPaste G i act fix := by
  rw [pasteSquareCells_actionWhisker]
  exact eqToIso_trans_whisker_cancel (B := SchPseudofunctor.{u})
    (trivialAction_actWhisker_snd G F) (faceDropPaste G i act fix)
    (coherentActionWhiskerMap_sndIso G act hOver)

end ActionWhisker

/-- The multiplication square and the projection to the last two factors have the same outer cell. -/
theorem coherentAction_hmr_cell_eq {S : Scheme.{u}} (G : Grp (Over S)) {F X : FppfSliceStack S}
    (i : StackOver.Hom (OnBase F) (OnBase X)) :
    eqToIso (congrArg (fun k => k.vcomp i.left)
        ((trivialDmStackGroupAction G F).mulWhisker_snd.trans
          (trivialDmStackGroupAction G F).faceDrop_snd.symm).symm) ≪≫
      pasteSquareCells (actionProductProjectionCell G i) (mulProductSquareCell G i) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (tripActionProductMap G i)
        (eqToIso ((trivialDmStackGroupAction G X).mulWhisker_snd.trans
          (trivialDmStackGroupAction G X).faceDrop_snd.symm)) =
    faceDropPaste G i (groupSchemeActionProjectionPseudofunctor G.X (OnBase X))
      (actionProductProjectionCell G i) := by
  rw [pasteSquareCells_mul, faceDropPaste, pasteSquareCells_faceDrop]
  exact bicategorySndCell_congr (B := SchPseudofunctor.{u})
    (trivialDmStackGroupAction G F).mulWhisker_snd (tripActionProductMap_sndIso G i).symm
    (trivialDmStackGroupAction G X).mulWhisker_snd (trivialDmStackGroupAction G F).faceDrop_snd
    (trivialDmStackGroupAction G X).faceDrop_snd

end HodgeAtoms
