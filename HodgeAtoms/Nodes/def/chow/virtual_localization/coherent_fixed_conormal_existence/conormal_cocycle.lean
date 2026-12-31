module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.conormal_pasting_ext

/-!
# The cocycle law of the conormal linearization
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

local notation "Mod(" X ")" =>
  SheafOfModules (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))

/-- The cocycle law for the quotient of two base changes of conormal modules, for an action that is
the projection. -/
theorem twoTermCocycleLaw_of_dmConormalBaseChange {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {F X X' X'' : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom F (schemeStack S)}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (G := G) F toBase)
    (hD : IsDeligneMumford (groupSchemeActionProduct G ⟨F, toBase⟩).X)
    (hX' : IsDeligneMumford X')
    (hT : IsDeligneMumford (tripDom (G := G) toBase)) (hX'' : IsDeligneMumford X'')
    (i : StackInGroupoids.Hom F X)
    (lin : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨F, toBase⟩)
        hF hD).obj (dmConormalModule i hX hF) ≅
      (dmModulePullback action.smul hF hD).obj (dmConormalModule i hX hF))
    {q : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨F, toBase⟩).X F}
    {m b r : StackInGroupoids.Hom (tripDom (G := G) toBase)
      (groupSchemeActionProduct G ⟨F, toBase⟩).X}
    (hm : m = action.mulWhisker) (hb : b = action.assoc.vcomp action.actWhisker)
    (hr : r = action.faceDrop) (hs : q = action.smul)
    (hq : q = groupSchemeActionProjectionPseudofunctor G ⟨F, toBase⟩)
    (j : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨F, toBase⟩).X X')
    (p a : StackInGroupoids.Hom X' X)
    (before : Cell((groupSchemeActionProduct G ⟨F, toBase⟩).X, X; q.vcomp i, j.vcomp p))
    (after : Cell((groupSchemeActionProduct G ⟨F, toBase⟩).X, X; q.vcomp i, j.vcomp a))
    (i'' : StackInGroupoids.Hom (tripDom (G := G) toBase) X'')
    {mX bX rX : StackInGroupoids.Hom X'' X'}
    (cm : Cell(tripDom (G := G) toBase, X'; m.vcomp j, i''.vcomp mX))
    (cb : Cell(tripDom (G := G) toBase, X'; b.vcomp j, i''.vcomp bX))
    (cr : Cell(tripDom (G := G) toBase, X'; r.vcomp j, i''.vcomp rX))
    (e₁ : m.vcomp q = r.vcomp q) (e₂ : m.vcomp q = b.vcomp q) (e₃ : b.vcomp q = r.vcomp q)
    (η₁ : Cell(X'', X; mX.vcomp p, rX.vcomp p)) (η₂ : Cell(X'', X; mX.vcomp a, bX.vcomp a))
    (η₃ : Cell(X'', X; bX.vcomp p, rX.vcomp a))
    (hcell₁ : eqToIso (congrArg (fun k => k.vcomp i) e₁.symm) ≪≫ pasteSquareCells before cm ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i'' η₁ = pasteSquareCells before cr)
    (hcell₂ : eqToIso (congrArg (fun k => k.vcomp i) e₂.symm) ≪≫ pasteSquareCells after cm ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i'' η₂ = pasteSquareCells after cb)
    (hcell₃ : eqToIso (congrArg (fun k => k.vcomp i) e₃.symm) ≪≫ pasteSquareCells before cb ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i'' η₃ = pasteSquareCells after cr)
    [IsIso (dmConormalBaseChange hF hX hD hX' i p q j before)]
    [IsIso (dmConormalBaseChange hF hX hD hX' i a q j after)]
    [IsIso (dmConormalBaseChange hD hX' hT hX'' j rX r i'' cr)]
    (hlin : HEq lin.inv (asIso (dmConormalBaseChange hF hX hD hX' i p q j before) ≪≫
      (asIso (dmConormalBaseChange hF hX hD hX' i a q j after)).symm).inv) :
    twoTermCocycleLaw S G hF action hD hT lin :=
  twoTermCocycleLaw_of_common_target hF action hD hT lin hm hb hr hs hq _ _ hlin
    (dmConormalBaseChange hD hX' hT hX'' j mX m i'' cm)
    (dmConormalBaseChange hD hX' hT hX'' j bX b i'' cb)
    (dmConormalBaseChange hD hX' hT hX'' j rX r i'' cr) e₁ e₂ e₃
    (dmConormalBaseChange_compare hF hX hD hX' hT hX'' i q j before before i'' cm cr e₁ η₁ hcell₁)
    (dmConormalBaseChange_compare hF hX hD hX' hT hX'' i q j after after i'' cm cb e₂ η₂ hcell₂)
    (dmConormalBaseChange_compare hF hX hD hX' hT hX'' i q j before after i'' cb cr e₃ η₃ hcell₃)

end HodgeAtoms
