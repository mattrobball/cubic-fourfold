module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.coherent_cells
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.bicategory_square_cells
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.DmStackGroupAction
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.fibre_average_transport
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares

/-!
# Coherent cells of a map of action groupoids along a homomorphism of groups

The cell of the third face is chosen so that the law of the second face holds. Then the four laws
of the map of action groupoids follow from its laws at the unit and at the third face.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Pseudofunctor.StrongTrans.homCategory

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

local notation "eqc" => @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _

/-- A cell into an action product `T × X` can be chosen with a prescribed pasting with the equality
cell of the projections, as soon as the two maps have the same first projection. -/
theorem exists_cell_to_actionProduct {S : Scheme.{u}} {T : Over S} [GrpObj T]
    {F X P Q W : StackInGroupoids.{u}} {toBaseX : StackInGroupoids.Hom X (schemeStack S)}
    {i : StackInGroupoids.Hom F X} {p : StackInGroupoids.Hom P F}
    {h : StackInGroupoids.Hom P (groupSchemeActionProduct T ⟨X, toBaseX⟩).X}
    (hs : h.vcomp (groupSchemeActionProjectionPseudofunctor T ⟨X, toBaseX⟩) = p.vcomp i)
    {k : StackInGroupoids.Hom Q P} {q : StackInGroupoids.Hom Q W}
    {l : StackInGroupoids.Hom W (groupSchemeActionProduct T ⟨X, toBaseX⟩).X}
    (hf : (k.vcomp h).vcomp (actFst (G := T) toBaseX) = (q.vcomp l).vcomp (actFst (G := T) toBaseX))
    (c : Cell(Q, X; (k.vcomp p).vcomp i,
      q.vcomp (l.vcomp (groupSchemeActionProjectionPseudofunctor T ⟨X, toBaseX⟩)))) :
    ∃ d : Cell(Q, (groupSchemeActionProduct T ⟨X, toBaseX⟩).X; k.vcomp h, q.vcomp l),
      pasteSquareCells (eqc hs.symm) d = c :=
  ⟨twoFibreProductHomIso (groupToBase (S := S) (G := T)) toBaseX (eqc hf)
      (bicategoryUnpaste (B := SchPseudofunctor.{u}) (eqc hs.symm) c),
    bicategoryPaste_of_whiskerRight_eq (B := SchPseudofunctor.{u}) (eqc hs.symm) _ c
      (twoFibreProductHomIso_whiskerRight_snd (groupToBase (S := S) (G := T)) toBaseX (eqc hf) _)⟩

/-- Left whiskering of an equality cell is an equality cell. -/
private theorem whiskerLeft_eqc {A B C : StackInGroupoids.{u}} (q : StackInGroupoids.Hom A B)
    {b₁ b₂ : StackInGroupoids.Hom B C} (e : b₁ = b₂) :
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) q (eqc e) =
      eqc (congrArg (fun k => q.vcomp k) e) := by
  subst e
  apply Iso.ext
  exact Bicategory.whiskerLeft_id (B := SchPseudofunctor.{u}) q b₁

/-- The pasting of two equality cells is an equality cell. -/
private theorem paste_eqc {F X P Q Z W : StackInGroupoids.{u}} {i : StackInGroupoids.Hom F X}
    {p' : StackInGroupoids.Hom P F} {h : StackInGroupoids.Hom P Q} {p : StackInGroupoids.Hom Q X}
    (hs : p'.vcomp i = h.vcomp p) {k : StackInGroupoids.Hom Z P} {l : StackInGroupoids.Hom W Q}
    {v : StackInGroupoids.Hom Z W} (y : k.vcomp h = v.vcomp l) :
    ∃ e, pasteSquareCells (eqc hs) (eqc y) = eqc e :=
  ⟨(Category.assoc (obj := StackInGroupoids.{u}) k _ i).trans
    ((congrArg (fun z : StackInGroupoids.Hom P X => k.vcomp z) hs).trans
      ((Category.assoc (obj := StackInGroupoids.{u}) k h p).symm.trans
        ((congrArg (fun z : StackInGroupoids.Hom Z Q => z.vcomp p) y).trans
          (Category.assoc (obj := StackInGroupoids.{u}) v l p)))),
    pasteSquareCells_eqToIso hs y _⟩

/-- Consider a map of action groupoids that commutes with the projections, the units and the first
two faces, and a cell comparing the actions. If cells of the third face can be chosen with a
prescribed pasting, the unit law holds, and the law of the third face follows from the laws of the
first two, then the map has coherent cells. -/
theorem exists_coherentActionCells {F X TF TX TTF TTX : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom F X} {h : StackInGroupoids.Hom TF TX}
    {hh : StackInGroupoids.Hom TTF TTX}
    {p a : StackInGroupoids.Hom TX X} {p' a' : StackInGroupoids.Hom TF F}
    {uF : StackInGroupoids.Hom F TF} {uX : StackInGroupoids.Hom X TX}
    {d₀ d₁ d₂ : StackInGroupoids.Hom TTX TX} {e₀ e₁ e₂ : StackInGroupoids.Hom TTF TF}
    (hs : p'.vcomp i = h.vcomp p) (after : Cell(TF, X; a'.vcomp i, h.vcomp a))
    (yu : uF.vcomp h = i.vcomp uX) (y₀ : e₀.vcomp h = hh.vcomp d₀) (y₁ : e₁.vcomp h = hh.vcomp d₁)
    (Hp : uX.vcomp p = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (Ha : uX.vcomp a = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (Ep : uF.vcomp p' = Pseudofunctor.StrongTrans.id F.toSchPseudofunctor)
    (Ea : uF.vcomp a' = Pseudofunctor.StrongTrans.id F.toSchPseudofunctor)
    (H₀₁ : d₁.vcomp p = d₀.vcomp p) (H₀₂ : d₀.vcomp a = d₂.vcomp p)
    (H₂₁ : d₂.vcomp a = d₁.vcomp a)
    (E₀₁ : e₁.vcomp p' = e₀.vcomp p') (E₀₂ : e₀.vcomp a' = e₂.vcomp p')
    (E₂₁ : e₂.vcomp a' = e₁.vcomp a')
    (lift : ∀ c : Cell(TTF, X; (e₂.vcomp p').vcomp i, hh.vcomp (d₂.vcomp p)),
      ∃ d : Cell(TTF, TX; e₂.vcomp h, hh.vcomp d₂), pasteSquareCells (eqc hs) d = c)
    (U : pasteSquareCells (eqc hs) (eqc yu) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i (eqc Hp) =
      eqc (congrArg (fun k => k.vcomp i) (Ep.trans Ea.symm)) ≪≫ pasteSquareCells after (eqc yu) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i (eqc Ha))
    (M : ∀ c₂ : Cell(TTF, TX; e₂.vcomp h, hh.vcomp d₂),
      pasteSquareCells (eqc hs) (eqc y₁) ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) hh (eqc H₀₁) =
        eqc (congrArg (fun k => k.vcomp i) E₀₁) ≪≫ pasteSquareCells (eqc hs) (eqc y₀) →
      pasteSquareCells after (eqc y₀) ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) hh (eqc H₀₂) =
        eqc (congrArg (fun k => k.vcomp i) E₀₂) ≪≫ pasteSquareCells (eqc hs) c₂ →
      pasteSquareCells after c₂ ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) hh (eqc H₂₁) =
        eqc (congrArg (fun k => k.vcomp i) E₂₁) ≪≫ pasteSquareCells after (eqc y₁)) :
    ∃ c₂ : Cell(TTF, TX; e₂.vcomp h, hh.vcomp d₂),
      CoherentActionCells (eqc hs) after (eqc yu) (eqc y₀) (eqc y₁) c₂
        Hp Ha Ep Ea H₀₁ H₀₂ H₂₁ E₀₁ E₀₂ E₂₁ := by
  obtain ⟨c₂, h₂⟩ := lift ((eqc (congrArg (fun k => k.vcomp i) E₀₂)).symm ≪≫
    pasteSquareCells after (eqc y₀) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) hh (eqc H₀₂))
  have first : pasteSquareCells (eqc hs) (eqc y₁) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) hh (eqc H₀₁) =
      eqc (congrArg (fun k => k.vcomp i) E₀₁) ≪≫ pasteSquareCells (eqc hs) (eqc y₀) := by
    obtain ⟨p₁, q₁⟩ := paste_eqc hs y₁
    obtain ⟨p₀, q₀⟩ := paste_eqc hs y₀
    rw [q₁, q₀, whiskerLeft_eqc hh H₀₁, eqToIso_trans, eqToIso_trans]
  have second : pasteSquareCells after (eqc y₀) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) hh (eqc H₀₂) =
      eqc (congrArg (fun k => k.vcomp i) E₀₂) ≪≫ pasteSquareCells (eqc hs) c₂ := by
    rw [h₂]
    exact (Iso.self_symm_id_assoc _ _).symm
  exact ⟨c₂, ⟨U, first, second, M c₂ first second⟩⟩

end HodgeAtoms
