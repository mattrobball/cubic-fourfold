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

/-- A change of principal test preserving the torsor parameter identifies the
two evaluated families pointwise when the quotient witnesses are aligned. -/
theorem mixedPrincipalOrdinary {S : Scheme.{0}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ V, IsGroupoid (F.obj ⟨op V⟩))
    {D X C : SchPseudofunctor.{0}} (z₀ : D ⟶ X) (c₀ : X ⟶ C)
    (B : C.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (t : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
    (u : ∀ x : D.CoGrothendieck, x.base ⟶ t.fiber.E.left) :
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let z := map z₀
    let c := map c₀
    let W := c ⋙ B
    let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
    let E := torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    ∀ χ : (B ⋙ Pseudofunctor.CoGrothendieck.forget _) ⋙ totalProj H ≅
        Pseudofunctor.CoGrothendieck.forget C,
    let a := Functor.isoWhiskerLeft (z ⋙ c) χ
    let sectionType := (z ⋙ R) ⋙ Pseudofunctor.CoGrothendieck.forget H ⟶ (z ⋙ R) ⋙ E
    let eval := fun (p : D.CoGrothendieck ⥤ F.CoGrothendieck)
        (hp : ∀ x, (p.obj x).base.left = x.base)
        (ρ : R ⟶ (Functor.const _).obj t) (s : sectionType) =>
      ∀ x,
        let w := W.obj (z.obj x)
        let y := coherentEquivariantMap_at G A ((torsorTotalSpace G).obj w.base) w.base.base
          (s.app x) w.fiber
        (s.app x ≫ E.map (ρ.app (z.obj x))).left = a.hom.app x ≫ u x ∧
        ∃ e : (⟨w.base.base, y⟩ : F.CoGrothendieck) ≅ p.obj x,
          e.hom.base.left = a.hom.app x ≫ eqToHom (hp x).symm
    ∀ (p q : D.CoGrothendieck ⥤ F.CoGrothendieck)
      (hp : ∀ x, (p.obj x).base.left = x.base) (hq : ∀ x, (q.obj x).base.left = x.base)
      (ρ σ : R ⟶ (Functor.const _).obj t) (s s' : sectionType),
      s ≫ Functor.whiskerLeft (z ⋙ R) (torsorTotalProjection G) = 𝟙 _ →
      s' ≫ Functor.whiskerLeft (z ⋙ R) (torsorTotalProjection G) = 𝟙 _ →
      eval p hp ρ s → eval q hq σ s' →
      ∀ (L : D ⟶ D), (∀ x, u ((map L).obj x) = u x) →
      (∀ x, ∃ i : c.obj (z.obj ((map L).obj x)) ≅ c.obj (z.obj x),
        i.hom.base = 𝟙 x.base ∧ (B.map i.hom).base ≫ σ.app (z.obj x) =
          ρ.app (z.obj ((map L).obj x))) →
      ∀ x, ∃ e : p.obj ((map L).obj x) ≅ q.obj x,
        e.hom.base.left = eqToHom ((hp ((map L).obj x)).trans (hq x).symm) := by
  intro H z c W R E χ a sectionType eval p q hp hq ρ σ s s' hs hs' h h' L hu hi x
  let y := (map L).obj x
  obtain ⟨i, hb, hm⟩ := hi x
  have hn := χ.hom.naturality i.hom
  change (B.map i.hom).base.base.left ≫ a.hom.app x = a.hom.app y ≫ i.hom.base at hn
  rw [hb] at hn
  have hbase := hn.trans (Category.comp_id (a.hom.app y))
  have hv := (h y).1
  have hy : u y = u x := hu x
  rw [hy] at hv
  exact mixedPrincipalPointwise G A hF (B.mapIso i) (ρ.app (z.obj y)) (σ.app (z.obj x)) hm
    (s.app y) (s'.app x) (NatTrans.congr_app hs y) (NatTrans.congr_app hs' x)
    (a.hom.app y) (a.hom.app x) (u x) hbase hv (h' x).1 (hp y) (hq x) (h y).2 (h' x).2

end HodgeAtoms.Stack
