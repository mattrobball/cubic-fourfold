module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.scheme_corner
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows

import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u

set_option backward.isDefEq.respectTransparency false in
/-- A square of schemes over a stack is Cartesian if every comparison
between two tests determines a unique lift with the right projections,
the lift determines the comparison, and the given cell recovers each test. -/
theorem schemeCornerCartesianOfMaps {U S B : Scheme.{u}} {D : StackInGroupoids.{u}}
    (t : (schemeStack S).toSchPseudofunctor ⟶ D.toSchPseudofunctor)
    (c : (schemeStack B).toSchPseudofunctor ⟶ D.toSchPseudofunctor)
    (s : U ⟶ S) (p : U ⟶ B)
    (η : (show (schemeStack U).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor from
        schemeStackMap s) ≫ t ≅
      (show (schemeStack U).toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor from
        schemeStackMap p) ≫ c)
    (h : ∀ T : Scheme.{u},
      let V : LocallyDiscrete Scheme.{u}ᵒᵖ := ⟨op T⟩
      ∃ R : ∀ (a : T ⟶ S) (b : T ⟶ B),
        ((t.app V).toFunctor.obj ⟨⟨a⟩⟩ ⟶ (c.app V).toFunctor.obj ⟨⟨b⟩⟩) → (T ⟶ U) → Prop,
        (∀ a b θ, ∃! x, R a b θ x) ∧
        (∀ a b θ x, R a b θ x → x ≫ s = a ∧ x ≫ p = b) ∧
        (∀ a b θ φ x, R a b θ x → R a b φ x → θ = φ) ∧
        ∀ x : T ⟶ U, R (x ≫ s) (x ≫ p) ((η.hom.as.app V).toNatTrans.app ⟨⟨x⟩⟩) x) :
    IsTwoCartesianWithCell (F := schemeStack S) (X := D) (F' := schemeStack U) (X' := schemeStack B) t c (schemeStackMap s) (schemeStackMap p) η := by
  refine schemeCornerCartesianOfUnique (D := D) (U := U) (S := S) (B := B) (s := schemeStackMap s) (π := schemeStackMap p) (t := t) (c := c) η ?_
  rintro ⟨⟨T⟩⟩ ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ θ
  obtain ⟨R, hr, hp, hi, hc⟩ := h T
  let V : LocallyDiscrete Scheme.{u}ᵒᵖ := ⟨op T⟩
  have left (a : T ⟶ S) (b : T ⟶ B)
      (φ : (t.app V).toFunctor.obj ⟨⟨a⟩⟩ ⟶ (c.app V).toFunctor.obj ⟨⟨b⟩⟩) :
      (t.app V).toFunctor.map (𝟙 (show (schemeStack S).toSchPseudofunctor.obj V from ⟨⟨a⟩⟩)) ≫ φ = φ :=
    (congrArg (· ≫ φ) ((t.app V).toFunctor.map_id ⟨⟨a⟩⟩)).trans (Category.id_comp φ)
  have right (a : T ⟶ S) (b : T ⟶ B)
      (φ : (t.app V).toFunctor.obj ⟨⟨a⟩⟩ ⟶ (c.app V).toFunctor.obj ⟨⟨b⟩⟩) :
      φ ≫ (c.app V).toFunctor.map (𝟙 (show (schemeStack B).toSchPseudofunctor.obj V from ⟨⟨b⟩⟩)) = φ :=
    (congrArg (φ ≫ ·) ((c.app V).toFunctor.map_id ⟨⟨b⟩⟩)).trans (Category.comp_id φ)
  obtain ⟨x, hx, hu⟩ := hr a b θ
  refine ⟨⟨⟨x⟩⟩, ?_, ?_⟩
  · obtain ⟨rfl, rfl⟩ := hp a b θ x hx
    refine ⟨𝟙 _, 𝟙 _, ?_⟩
    exact (left (x ≫ s) (x ≫ p) θ).trans ((hi _ _ _ _ x hx (hc x)).trans
      (right (x ≫ s) (x ≫ p) ((η.hom.as.app V).toNatTrans.app ⟨⟨x⟩⟩)).symm)
  · rintro ⟨⟨y⟩⟩ ⟨f, g, he⟩
    have ha : y ≫ s = a := f.eq
    have hb : y ≫ p = b := g.eq
    subst a b
    rw [HodgeAtoms.schemeStack_hom_subsingleton (S := S) ⟨op T⟩ f (𝟙 _),
      HodgeAtoms.schemeStack_hom_subsingleton (S := B) ⟨op T⟩ g (𝟙 _)] at he
    have he' := (left (y ≫ s) (y ≫ p) θ).symm.trans (he.trans
      (right (y ≫ s) (y ≫ p) ((η.hom.as.app V).toNatTrans.app ⟨⟨y⟩⟩)))
    have hy := hu y (Eq.mpr (congrArg (fun φ => R (y ≫ s) (y ≫ p) φ y) he') (hc y))
    subst y
    rfl

end HodgeAtoms.Stack
