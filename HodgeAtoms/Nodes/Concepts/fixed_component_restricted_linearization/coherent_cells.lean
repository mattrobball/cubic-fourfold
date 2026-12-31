module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.etale_square_pasting

/-!
# Compatibility of the cells of a map of action groupoids

The compatibility conditions, with the unit and the faces, of the cells relating two action
groupoids over a map of stacks.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Pseudofunctor.StrongTrans.homCategory

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

local notation "eqc" => @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _

/-- The cells of a map of action groupoids over `i : F → X` are compatible with the unit and with
the three faces. Here `p, a` and `p', a'` are the projection and action of the two groupoids, `h`
and `hh` the maps of their arrows and of their pairs of arrows. -/
structure CoherentActionCells {F X TF TX TTF TTX : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom F X} {h : StackInGroupoids.Hom TF TX}
    {hh : StackInGroupoids.Hom TTF TTX}
    {p a : StackInGroupoids.Hom TX X} {p' a' : StackInGroupoids.Hom TF F}
    {uF : StackInGroupoids.Hom F TF} {uX : StackInGroupoids.Hom X TX}
    {d₀ d₁ d₂ : StackInGroupoids.Hom TTX TX} {e₀ e₁ e₂ : StackInGroupoids.Hom TTF TF}
    (before : Cell(TF, X; p'.vcomp i, h.vcomp p))
    (after : Cell(TF, X; a'.vcomp i, h.vcomp a))
    (cu : Cell(F, TX; uF.vcomp h, i.vcomp uX))
    (c₀ : Cell(TTF, TX; e₀.vcomp h, hh.vcomp d₀))
    (c₁ : Cell(TTF, TX; e₁.vcomp h, hh.vcomp d₁))
    (c₂ : Cell(TTF, TX; e₂.vcomp h, hh.vcomp d₂))
    (Hp : uX.vcomp p = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (Ha : uX.vcomp a = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (Ep : uF.vcomp p' = Pseudofunctor.StrongTrans.id F.toSchPseudofunctor)
    (Ea : uF.vcomp a' = Pseudofunctor.StrongTrans.id F.toSchPseudofunctor)
    (H₀₁ : d₁.vcomp p = d₀.vcomp p) (H₀₂ : d₀.vcomp a = d₂.vcomp p)
    (H₂₁ : d₂.vcomp a = d₁.vcomp a)
    (E₀₁ : e₁.vcomp p' = e₀.vcomp p') (E₀₂ : e₀.vcomp a' = e₂.vcomp p')
    (E₂₁ : e₂.vcomp a' = e₁.vcomp a') : Prop where
  unit : pasteSquareCells before cu ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i (eqc Hp) =
    eqc (congrArg (fun k => k.vcomp i) (Ep.trans Ea.symm)) ≪≫ pasteSquareCells after cu ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i (eqc Ha)
  first : pasteSquareCells before c₁ ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) hh (eqc H₀₁) =
    eqc (congrArg (fun k => k.vcomp i) E₀₁) ≪≫ pasteSquareCells before c₀
  second : pasteSquareCells after c₀ ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) hh (eqc H₀₂) =
    eqc (congrArg (fun k => k.vcomp i) E₀₂) ≪≫ pasteSquareCells before c₂
  third : pasteSquareCells after c₂ ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) hh (eqc H₂₁) =
    eqc (congrArg (fun k => k.vcomp i) E₂₁) ≪≫ pasteSquareCells after c₁

end HodgeAtoms
