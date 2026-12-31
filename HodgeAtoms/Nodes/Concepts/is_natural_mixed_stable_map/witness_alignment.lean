module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.twist

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open TauCeti.Stack.twoFiberProduct
open Pseudofunctor.CoGrothendieck (map ι)

namespace HodgeAtoms.Stack

set_option cleanup.letToHave false

/-- An alignment of two gluing twists identifies their witnesses over the identity test. -/
theorem mixedWitnessAlignment {S : Scheme.{0}} {X B Y : StackOver S}
    (q : StackOver.Hom X Y) (p : StackOver.Hom B Y)
    {D₁ T C : Type*} [Category* D₁] [Category* T] [Category* C]
    (s : X.X.toSchPseudofunctor.CoGrothendieck ⥤ D₁) (E : D₁ ⥤ T) (U : T ⥤ C) (t : C) :
    let D := TauCeti.Stack.twoFiberProduct.{1, 0} q.left p.left
    let c := Pseudofunctor.CoGrothendieck.map (fst.{1, 0} q.left p.left)
    let R := (c ⋙ s ⋙ E) ⋙ U
    let J := snd.{1, 0} q.left p.left ≫ p.left
    let L := fun e : J ≅ J =>
      lift.{1, 0} q.left p.left (fst.{1, 0} q.left p.left) (snd.{1, 0} q.left p.left)
        (iso.{1, 0} q.left p.left ≪≫ e)
    ∀ (ρ σ₁ σ₂ : R ⟶ (Functor.const _).obj t),
    let normalized := fun (σ : R ⟶ (Functor.const _).obj t) (e : J ≅ J) =>
      ∀ (x : D.CoGrothendieck) (i : ((J.app ⟨op x.base⟩).toFunctor.obj x.fiber) ≅
          ((J.app ⟨op x.base⟩).toFunctor.obj x.fiber)),
        i.hom = (e.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber →
        ρ.app ⟨x.base, ⟨x.fiber.fst, x.fiber.snd, x.fiber.iso ≪≫ i⟩⟩ = σ.app x
    ∀ (e₁ e₂ : J ≅ J), normalized σ₁ e₁ → normalized σ₂ e₂ →
      ∀ (τ : D ⟶ D), ((τ ≫ L e₁) ≅ L e₂) → ∀ x : D.CoGrothendieck,
        ∃ i : c.obj ((Pseudofunctor.CoGrothendieck.map τ).obj x) ≅ c.obj x, i.hom.base = 𝟙 x.base ∧
          U.map ((s ⋙ E).map i.hom) ≫ σ₂.app x = σ₁.app ((Pseudofunctor.CoGrothendieck.map τ).obj x) := by
  intro D c R J L ρ σ₁ σ₂ normalized e₁ e₂ h₁ h₂ τ θ x
  let y := (Pseudofunctor.CoGrothendieck.map τ).obj x
  let f := (ι D x.base).mapIso
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ ⟨op x.base⟩)).app x.fiber)
  let i := c.mapIso f
  refine ⟨i, rfl, ?_⟩
  have hn := ρ.naturality f.hom
  simp only [Functor.const_obj_map, Functor.const_obj_obj, Category.comp_id] at hn
  let b := snd.{1, 0} q.left p.left
  have hy := h₁ y (liftIso.{1, 0} p.left p.left b b e₁ ⟨op y.base⟩ y.fiber) rfl
  have hx := h₂ x (liftIso.{1, 0} p.left p.left b b e₂ ⟨op x.base⟩ x.fiber) rfl
  exact (congrArg (fun a => R.map f.hom ≫ a) hx.symm).trans (hn.trans hy)

end HodgeAtoms.Stack
