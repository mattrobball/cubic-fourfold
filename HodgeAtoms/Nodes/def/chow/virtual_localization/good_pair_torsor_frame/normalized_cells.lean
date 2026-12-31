module
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.cells
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order_comodule_action_2cells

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
theorem exists_coherentActionCells_of_unit {F X TF TX TTF TTX : StackInGroupoids.{u}}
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
    (norm : ∃ e, Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) uF after = eqc e)
    (s : StackInGroupoids.Hom F TTF)
    (s₀ : s.vcomp e₀ = uF) (s₁ : s.vcomp e₁ = uF) (s₂ : s.vcomp e₂ = uF)
    (st : s.vcomp (e₂.vcomp h) = s.vcomp (hh.vcomp d₂))
    (inj : ∀ {l r : StackInGroupoids.Hom F TX} (α β : Cell(F, TX; l, r)),
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) α p =
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) β p → α = β)
    (rigid : ∀ {l r : StackInGroupoids.Hom TTF X} (α β : Cell(TTF, X; l, r)),
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) s α =
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) s β → α = β) :
    ∃ c₂ : Cell(TTF, TX; e₂.vcomp h, hh.vcomp d₂),
      CoherentActionCells (eqc hs) after (eqc yu) (eqc y₀) (eqc y₁) c₂
        Hp Ha Ep Ea H₀₁ H₀₂ H₂₁ E₀₁ E₀₂ E₂₁ := by
  have sym : ∀ {A B : SchPseudofunctor.{u}} {x y : A ⟶ B} (e : x = y),
      (eqc e).symm = eqc e.symm := by
    intro A B x y e
    subst y
    rfl
  have strip : ∀ {A B : SchPseudofunctor.{u}} {x y z t : A ⟶ B} (l : x = y)
      (α : y ≅ z) (r : z = t) (d : x = t),
      eqc l ≪≫ α ≪≫ eqc r = eqc d → ∃ e, α = eqc e := by
    intro A B x y z t l α r d hα
    subst x t
    refine ⟨d, ?_⟩
    simpa only [eqToIso_refl, Iso.refl_trans, Iso.trans_refl] using hα
  obtain ⟨en, hn⟩ := norm
  refine exists_coherentActionCells hs after yu y₀ y₁ Hp Ha Ep Ea H₀₁ H₀₂ H₂₁
    E₀₁ E₀₂ E₂₁ lift ?_ ?_
  · simp only [pasteSquareCells, strongTrans_associator_eq, sym, whiskerLeftIso_eqToIso,
      whiskerRightIso_eqToIso, hn, eqToIso_trans]
  intro c₂ _ law
  have atUnit : ∀ (b : StackInGroupoids.Hom TTF TF) (_ : s.vcomp b = uF),
      ∃ e, Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) s
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) b after) = eqc e := by
    intro b hb
    have ha : Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (s.vcomp b) after =
        eqc ((congrArg (fun k : StackInGroupoids.Hom F TF => k.vcomp (a'.vcomp i)) hb).trans
          (en.trans (congrArg (fun k : StackInGroupoids.Hom F TF => k.vcomp (h.vcomp a)) hb.symm))) := by
      generalize s.vcomp b = u at hb ⊢
      subst u
      exact hn
    exact strip _ _ _ _ ((whisker_comp_left s b after).symm.trans ha)
  obtain ⟨e₀', he₀⟩ := atUnit e₀ s₀
  obtain ⟨e₁', he₁⟩ := atUnit e₁ s₁
  obtain ⟨e₂', he₂⟩ := atUnit e₂ s₂
  have hl := congrArg (fun α => Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) s α) law
  simp only [pasteSquareCells, strongTrans_associator_eq, sym, whiskerLeftIso_trans,
    whiskerLeftIso_eqToIso, whiskerRightIso_eqToIso, he₀, eqToIso_trans, ← Iso.trans_assoc] at hl
  have hc : ∃ e, Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) s
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c₂ p) = eqc e := by
    rw [Iso.trans_assoc] at hl
    exact strip _ _ _ _ hl.symm
  obtain ⟨ec, hcell⟩ := hc
  have h₂ : Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) s c₂ = eqc st := by
    apply inj
    rw [whiskerLeft_whiskerRight, hcell, whiskerRightIso_eqToIso, eqToIso_trans, eqToIso_trans]
  apply rigid
  have ha := whiskerLeft_whiskerRight s c₂ a
  rw [h₂, whiskerRightIso_eqToIso] at ha
  obtain ⟨ea, hea⟩ := strip _ _ _ _ ha.symm
  simp only [pasteSquareCells, strongTrans_associator_eq, sym, whiskerLeftIso_trans,
    whiskerLeftIso_eqToIso, whiskerRightIso_eqToIso, he₁, he₂, hea, eqToIso_trans]

end HodgeAtoms
