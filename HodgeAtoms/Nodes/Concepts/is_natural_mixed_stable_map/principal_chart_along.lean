module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.principal_ordinary_along
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.chart_precomp_along

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonoidalCategory MonObj
open Pseudofunctor.CoGrothendieck (map)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)

/-- Two charts on principal covers of two spaces give isomorphic families along a map of the covers,
when their torsor witnesses are aligned and ordinary families can be compared test by test. -/
theorem mixedPrincipalChartComparison_along {D D' : StackInGroupoids.{0}}
    (X : Over S) (n : ℕ) (P : (markedMapSlicePseudofunctor X.hom n).ObjectProperty)
    [P.IsClosedUnderMapObj] {B : Scheme.{0}} (Y : Over B)
    (Q : (markedMapSlicePseudofunctor Y.hom n).ObjectProperty) [Q.IsClosedUnderMapObj]
    (G : Grp (Over S)) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) P.fullsubcategory)
    (hF : ∀ V, IsGroupoid (P.fullsubcategory.obj ⟨op V⟩))
    {J J' C : SchPseudofunctor.{0}} (z₀ : D.toSchPseudofunctor ⟶ J) (c₀ : J ⟶ C)
    (z₁ : D'.toSchPseudofunctor ⟶ J') (c₁ : J' ⟶ C)
    (R₀ : C.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (t : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
    (u : ∀ x : D.toSchPseudofunctor.CoGrothendieck, x.base ⟶ t.fiber.E.left)
    (v : ∀ x : D'.toSchPseudofunctor.CoGrothendieck, x.base ⟶ t.fiber.E.left)
    (cover : (t.fiber.E ⊗ X).left ⟶ Y.left) :
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let E := torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    ∀ χ : (R₀ ⋙ Pseudofunctor.CoGrothendieck.forget _) ⋙ totalProj H ≅
        Pseudofunctor.CoGrothendieck.forget C,
    let chart := fun {D : StackInGroupoids.{0}} {J : SchPseudofunctor.{0}}
        (z₀ : D.toSchPseudofunctor ⟶ J) (c₀ : J ⟶ C)
        (u : ∀ x : D.toSchPseudofunctor.CoGrothendieck, x.base ⟶ t.fiber.E.left)
        (g : J ⟶ sliceExtension Q.fullsubcategory)
        (ρ : (map c₀ ⋙ R₀) ⋙ Pseudofunctor.CoGrothendieck.forget _ ⟶ (Functor.const _).obj t) =>
      let R := (map c₀ ⋙ R₀) ⋙ Pseudofunctor.CoGrothendieck.forget _
      let z := map z₀
      ∃ (f : D.toSchPseudofunctor ⟶ sliceExtension P.fullsubcategory)
        (s : (z ⋙ R) ⋙ Pseudofunctor.CoGrothendieck.forget H ⟶ (z ⋙ R) ⋙ E),
        s ≫ Functor.whiskerLeft (z ⋙ R) (torsorTotalProjection G) = 𝟙 _ ∧
        let GY := map (z₀ ≫ g) ⋙ sliceExtensionTotalComparison Q.fullsubcategory
        let GX := map f ⋙ sliceExtensionTotalComparison P.fullsubcategory
        ∃ (hx : ∀ x, (GX.obj x).base.left = x.base) (hy : ∀ x, (GY.obj x).base.left = x.base)
          (k : ∀ x, (GY.obj x).fiber.obj.of.obj.curve.total ≅ (GX.obj x).fiber.obj.of.obj.curve.total),
          MarkedMapTotalCurveNatural Q P GY GX k ∧
          ∀ x,
            let w := (map c₀ ⋙ R₀).obj (z.obj x)
            let y := coherentEquivariantMap_at G A ((torsorTotalSpace G).obj w.base) w.base.base
              (s.app x) w.fiber
            let ξ := (GX.obj x).fiber.obj.of.obj
            let ζ := (GY.obj x).fiber.obj.of.obj
            let a := χ.hom.app ((map c₀).obj (z.obj x))
            (s.app x ≫ E.map (ρ.app (z.obj x))).left = a ≫ u x ∧
            (∃ e : (⟨w.base.base, y⟩ : P.fullsubcategory.CoGrothendieck) ≅ GX.obj x,
              e.hom.base.left = a ≫ eqToHom (hx x).symm) ∧
            (k x).hom ≫ ξ.curve.toBase = ζ.curve.toBase ≫ eqToHom ((hy x).trans (hx x).symm) ∧
            (∀ i, ζ.curve.marking i ≫ (k x).hom = eqToHom ((hy x).trans (hx x).symm) ≫ ξ.curve.marking i) ∧
            ∃ j : ξ.curve.total ⟶ (t.fiber.E ⊗ X).left,
              j ≫ (SemiCartesianMonoidalCategory.fst t.fiber.E X).left =
                ξ.curve.toBase ≫ eqToHom (hx x) ≫ u x ∧
              j ≫ (SemiCartesianMonoidalCategory.snd t.fiber.E X).left =
                ξ.map ≫ Limits.pullback.fst X.hom (GX.obj x).base.hom ∧
              ζ.map ≫ Limits.pullback.fst Y.hom (GY.obj x).base.hom = (k x).hom ≫ j ≫ cover
    (∀ f g : D.toSchPseudofunctor ⟶ sliceExtension P.fullsubcategory,
      ∀ (hp : ∀ x, ((map f ⋙ sliceExtensionTotalComparison P.fullsubcategory).obj x).base.left = x.base)
        (hq : ∀ x, ((map g ⋙ sliceExtensionTotalComparison P.fullsubcategory).obj x).base.left = x.base),
      (∀ x, ∃ e : (map f ⋙ sliceExtensionTotalComparison P.fullsubcategory).obj x ≅
          (map g ⋙ sliceExtensionTotalComparison P.fullsubcategory).obj x,
        e.hom.base.left = eqToHom ((hp x).trans (hq x).symm)) → Nonempty (f ≅ g)) →
    ∀ (g : J' ⟶ sliceExtension Q.fullsubcategory) (g' : J ⟶ sliceExtension Q.fullsubcategory)
      (ρ : (map c₁ ⋙ R₀) ⋙ Pseudofunctor.CoGrothendieck.forget _ ⟶ (Functor.const _).obj t)
      (σ : (map c₀ ⋙ R₀) ⋙ Pseudofunctor.CoGrothendieck.forget _ ⟶ (Functor.const _).obj t),
      chart z₁ c₁ v g ρ → chart z₀ c₀ u g' σ →
      ∀ (L : D.toSchPseudofunctor ⟶ D'.toSchPseudofunctor), (∀ x, v ((map L).obj x) = u x) →
      ((L ≫ z₁ ≫ g) ≫ sliceToBase Q.fullsubcategory ≅ (z₀ ≫ g') ≫ sliceToBase Q.fullsubcategory) →
      (∀ x, ∃ i : (map c₁).obj ((map z₁).obj ((map L).obj x)) ≅ (map c₀).obj ((map z₀).obj x),
        i.hom.base = 𝟙 x.base ∧ (R₀.map i.hom).base ≫ σ.app ((map z₀).obj x) =
          ρ.app ((map z₁).obj ((map L).obj x))) →
      Nonempty ((L ≫ z₁ ≫ g) ≅ z₀ ≫ g') := by
  intro H E χ chart natural g g' ρ σ
  rintro ⟨f, s, hs, hx, hy, k, nk, h⟩ ⟨f', s', hs', hx', hy', k', nk', h'⟩ L hu eg hi
  have point := mixedPrincipalOrdinary_along G A hF z₀ c₀ z₁ c₁ R₀ t u v χ
    (map f ⋙ sliceExtensionTotalComparison P.fullsubcategory)
    (map f' ⋙ sliceExtensionTotalComparison P.fullsubcategory) hx hx'
    ρ σ s s' hs hs' (fun x => ⟨(h x).1, (h x).2.1⟩)
    (fun x => ⟨(h' x).1, (h' x).2.1⟩) L hu hi
  have hf := natural (L ≫ f) f' (fun x => hx ((map L).obj x)) hx' point
  exact associatedFamily_iso_precomp_along t.fiber.E X n P Y cover Q L u v f f' (z₁ ≫ g) (z₀ ≫ g')
    hu eg hx hx' hy hy' k k' hf nk nk' (fun x => (h x).2.2) (fun x => (h' x).2.2)

end HodgeAtoms
