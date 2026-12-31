module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.stack_points

/-!
# The universal isomorphisms over a scheme of isomorphisms
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Stack.StacksBridge
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] CategoryTheory.uliftCategory

/-- A scheme which represents the isomorphisms between two maps to a stack carries, at its points,
isomorphisms which commute with restriction, determine the point over a given base point, and give
every isomorphism. -/
theorem exists_isomFamily {G : SchPseudofunctor.{u}} {P V : Scheme.{u}}
    (a b : (schemeStack P).toSchPseudofunctor ⟶ G) (q : V ⟶ P)
    (E : yoneda.obj V ≅ isomPointwise a b)
    (he : E.hom ≫ isomPointwiseToBase a b = yoneda.map q) :
    ∃ ρ : ∀ {Q : Scheme.{u}} (y : Q ⟶ V), (a.app ⟨op Q⟩).toFunctor.obj (mapObj (y ≫ q)) ≅
        (b.app ⟨op Q⟩).toFunctor.obj (mapObj (y ≫ q)),
      (∀ {Q Q' : Scheme.{u}} (f : Q' ⟶ Q) (y : Q ⟶ V),
        (Pseudofunctor.CoGrothendieck.ι G Q').map (ρ (f ≫ y)).hom ≫
            (Pseudofunctor.CoGrothendieck.map b).map
              (stackArrow f ((f ≫ y) ≫ q) (y ≫ q) (Category.assoc _ _ _).symm) =
          (Pseudofunctor.CoGrothendieck.map a).map
              (stackArrow f ((f ≫ y) ≫ q) (y ≫ q) (Category.assoc _ _ _).symm) ≫
            (Pseudofunctor.CoGrothendieck.ι G Q).map (ρ y).hom) ∧
      (∀ {Q : Scheme.{u}} (y y' : Q ⟶ V), y ≫ q = y' ≫ q → HEq (ρ y) (ρ y') → y = y') ∧
      ∀ {Q : Scheme.{u}} (p : Q ⟶ P) (j : (a.app ⟨op Q⟩).toFunctor.obj (mapObj p) ≅
          (b.app ⟨op Q⟩).toFunctor.obj (mapObj p)),
        ∃ y : Q ⟶ V, y ≫ q = p ∧ HEq (ρ y) j := by
  have hfst : ∀ (Q : Scheme.{u}) (y : Q ⟶ V), (E.hom.app (op Q) y).1 = y ≫ q := by
    intro Q y
    have h : (isomPointwiseToBase a b).app (op Q) (E.hom.app (op Q) y) = y ≫ q := by
      rw [← NatTrans.comp_app_apply, he]
      rfl
    rwa [isomPointwiseToBase_app] at h
  have h : ∀ (Q : Scheme.{u}) (y : Q ⟶ V), ∃ i : (a.app ⟨op Q⟩).toFunctor.obj (mapObj (y ≫ q)) ≅
      (b.app ⟨op Q⟩).toFunctor.obj (mapObj (y ≫ q)),
      E.hom.app (op Q) y = (⟨y ≫ q, i⟩ : isomPointwiseObj a b (op Q)) := by
    intro Q y
    have h := hfst Q y
    generalize E.hom.app (op Q) y = t at h ⊢
    obtain ⟨p, i⟩ := t
    obtain rfl : p = y ≫ q := h
    exact ⟨i, rfl⟩
  choose ρ hρ using h
  refine ⟨fun y => ρ _ y, ?_, ?_, ?_⟩
  · intro Q Q' f y
    have h₁ : E.hom.app (op Q') (f ≫ y) =
        (isomPointwise a b).map f.op (E.hom.app (op Q) y) :=
      NatTrans.naturality_apply E.hom f.op y
    rw [hρ, hρ, isomPointwise_map_apply] at h₁
    have key : ∀ (p : Q' ⟶ P) (i : (a.app ⟨op Q'⟩).toFunctor.obj (mapObj p) ≅
        (b.app ⟨op Q'⟩).toFunctor.obj (mapObj p)) (hp : p = (f ≫ y) ≫ q),
        (⟨(f ≫ y) ≫ q, ρ Q' (f ≫ y)⟩ : isomPointwiseObj a b (op Q')) = ⟨p, i⟩ →
        ∀ (j : (a.app ⟨op Q'⟩).toFunctor.obj (mapObj (f ≫ (y ≫ q))) ≅
          (b.app ⟨op Q'⟩).toFunctor.obj (mapObj (f ≫ (y ≫ q)))) (hj : p = f ≫ (y ≫ q)),
          HEq i j → j = transpIso f (ρ Q y) →
          (Pseudofunctor.CoGrothendieck.ι G Q').map (ρ Q' (f ≫ y)).hom ≫
              (Pseudofunctor.CoGrothendieck.map b).map
                (stackArrow f ((f ≫ y) ≫ q) (y ≫ q) (Category.assoc _ _ _).symm) =
            (Pseudofunctor.CoGrothendieck.map a).map
                (stackArrow f ((f ≫ y) ≫ q) (y ≫ q) (Category.assoc _ _ _).symm) ≫
              (Pseudofunctor.CoGrothendieck.ι G Q).map (ρ Q y).hom := by
      intro p i hp h₂ j hj hij hjt
      subst hp
      obtain rfl := eq_of_heq (Sigma.mk.inj h₂).2
      have square := transpIso_total_square a b f (y ≫ q) (y ≫ q) (ρ Q y)
      rw [← hjt] at square
      have gen : ∀ (p' : Q' ⟶ P) (hp' : f ≫ (y ≫ q) = p')
          (i' : (a.app ⟨op Q'⟩).toFunctor.obj (mapObj p') ≅
            (b.app ⟨op Q'⟩).toFunctor.obj (mapObj p')), HEq i' j →
          (Pseudofunctor.CoGrothendieck.ι G Q').map i'.hom ≫
              (Pseudofunctor.CoGrothendieck.map b).map (stackArrow f p' (y ≫ q) hp') =
            (Pseudofunctor.CoGrothendieck.map a).map (stackArrow f p' (y ≫ q) hp') ≫
              (Pseudofunctor.CoGrothendieck.ι G Q).map (ρ Q y).hom := by
        intro p' hp' i' hi'
        subst hp'
        obtain rfl := eq_of_heq hi'
        exact square
      exact gen _ (Category.assoc _ _ _).symm _ hij
    exact key _ _ (Sigma.mk.inj h₁).1.symm h₁ _ rfl HEq.rfl rfl
  · intro Q y y' hy hρy
    have h₁ : E.hom.app (op Q) y = E.hom.app (op Q) y' := by
      rw [hρ, hρ]
      exact Sigma.ext hy hρy
    have h₂ := congrArg (E.inv.app (op Q)) h₁
    rwa [Iso.hom_inv_id_app_apply, Iso.hom_inv_id_app_apply] at h₂
  · intro Q p j
    refine ⟨E.inv.app (op Q) (⟨p, j⟩ : isomPointwiseObj a b (op Q)), ?_⟩
    have h₁ : E.hom.app (op Q) (E.inv.app (op Q) (⟨p, j⟩ : isomPointwiseObj a b (op Q))) =
        (⟨p, j⟩ : isomPointwiseObj a b (op Q)) := Iso.inv_hom_id_app_apply E (op Q) _
    rw [hρ] at h₁
    exact Sigma.mk.inj h₁

end HodgeAtoms
