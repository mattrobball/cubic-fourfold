module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.principal_pointwise
public import HodgeAtoms.Nodes.Concepts.torsor_total_projection
public import HodgeAtoms.Nodes.Concepts.action_quotient_underlying_test_marking

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A map of principal tests preserving the torsor parameter identifies two evaluated families
pointwise when their quotient witnesses are aligned. The two families may live on different spaces. -/
theorem mixedPrincipalOrdinary_along {S : Scheme.{0}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ V, IsGroupoid (F.obj ⟨op V⟩))
    {D X D' X' C : SchPseudofunctor.{0}} (z₀ : D ⟶ X) (c₀ : X ⟶ C) (z₁ : D' ⟶ X') (c₁ : X' ⟶ C)
    (B : C.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (t : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
    (u : ∀ x : D.CoGrothendieck, x.base ⟶ t.fiber.E.left)
    (v : ∀ x : D'.CoGrothendieck, x.base ⟶ t.fiber.E.left) :
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let E := torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    let sec := fun {D X : SchPseudofunctor.{0}} (z₀ : D ⟶ X) (c₀ : X ⟶ C) =>
      ((map z₀ ⋙ (map c₀ ⋙ B) ⋙ Pseudofunctor.CoGrothendieck.forget _) ⋙
          Pseudofunctor.CoGrothendieck.forget H ⟶
        (map z₀ ⋙ (map c₀ ⋙ B) ⋙ Pseudofunctor.CoGrothendieck.forget _) ⋙ E)
    ∀ χ : (B ⋙ Pseudofunctor.CoGrothendieck.forget _) ⋙ totalProj H ≅
        Pseudofunctor.CoGrothendieck.forget C,
    let eval := fun {D X : SchPseudofunctor.{0}} (z₀ : D ⟶ X) (c₀ : X ⟶ C)
        (u : ∀ x : D.CoGrothendieck, x.base ⟶ t.fiber.E.left)
        (p : D.CoGrothendieck ⥤ F.CoGrothendieck)
        (hp : ∀ x, (p.obj x).base.left = x.base)
        (ρ : (map c₀ ⋙ B) ⋙ Pseudofunctor.CoGrothendieck.forget _ ⟶ (Functor.const _).obj t)
        (s : sec z₀ c₀) =>
      ∀ x,
        let w := (map c₀ ⋙ B).obj ((map z₀).obj x)
        let y := coherentEquivariantMap_at G A ((torsorTotalSpace G).obj w.base) w.base.base
          (s.app x) w.fiber
        (s.app x ≫ E.map (ρ.app ((map z₀).obj x))).left =
          χ.hom.app ((map c₀).obj ((map z₀).obj x)) ≫ u x ∧
        ∃ e : (⟨w.base.base, y⟩ : F.CoGrothendieck) ≅ p.obj x,
          e.hom.base.left = χ.hom.app ((map c₀).obj ((map z₀).obj x)) ≫ eqToHom (hp x).symm
    ∀ (p : D'.CoGrothendieck ⥤ F.CoGrothendieck) (q : D.CoGrothendieck ⥤ F.CoGrothendieck)
      (hp : ∀ x, (p.obj x).base.left = x.base) (hq : ∀ x, (q.obj x).base.left = x.base)
      (ρ : (map c₁ ⋙ B) ⋙ Pseudofunctor.CoGrothendieck.forget _ ⟶ (Functor.const _).obj t)
      (σ : (map c₀ ⋙ B) ⋙ Pseudofunctor.CoGrothendieck.forget _ ⟶ (Functor.const _).obj t)
      (s : sec z₁ c₁) (s' : sec z₀ c₀),
      s ≫ Functor.whiskerLeft (map z₁ ⋙ (map c₁ ⋙ B) ⋙ Pseudofunctor.CoGrothendieck.forget _)
        (torsorTotalProjection G) = 𝟙 _ →
      s' ≫ Functor.whiskerLeft (map z₀ ⋙ (map c₀ ⋙ B) ⋙ Pseudofunctor.CoGrothendieck.forget _)
        (torsorTotalProjection G) = 𝟙 _ →
      eval z₁ c₁ v p hp ρ s → eval z₀ c₀ u q hq σ s' →
      ∀ (L : D ⟶ D'), (∀ x, v ((map L).obj x) = u x) →
      (∀ x, ∃ i : (map c₁).obj ((map z₁).obj ((map L).obj x)) ≅ (map c₀).obj ((map z₀).obj x),
        i.hom.base = 𝟙 x.base ∧ (B.map i.hom).base ≫ σ.app ((map z₀).obj x) =
          ρ.app ((map z₁).obj ((map L).obj x))) →
      ∀ x, ∃ e : p.obj ((map L).obj x) ≅ q.obj x,
        e.hom.base.left = eqToHom ((hp ((map L).obj x)).trans (hq x).symm) := by
  intro H E sec χ eval p q hp hq ρ σ s s' hs hs' h h' L hu hi x
  let y := (map L).obj x
  let a := χ.hom.app ((map c₁).obj ((map z₁).obj y))
  let a' := χ.hom.app ((map c₀).obj ((map z₀).obj x))
  obtain ⟨i, hb, hm⟩ := hi x
  have hn := χ.hom.naturality i.hom
  change (B.map i.hom).base.base.left ≫ a' = a ≫ i.hom.base at hn
  rw [hb] at hn
  have hbase := hn.trans (Category.comp_id a)
  have hv := (h y).1
  have hy : v y = u x := hu x
  rw [hy] at hv
  exact mixedPrincipalPointwise G A hF (B.mapIso i) (ρ.app ((map z₁).obj y))
    (σ.app ((map z₀).obj x)) hm
    (s.app y) (s'.app x) (NatTrans.congr_app hs y) (NatTrans.congr_app hs' x)
    a a' (u x) hbase hv (h' x).1 (hp y) (hq x) (h y).2 (h' x).2

end HodgeAtoms.Stack
