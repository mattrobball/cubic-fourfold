module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.chart_precomp
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.principal_ordinary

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

/-- Aligned torsor witnesses give isomorphic associated families on a principal
chart where ordinary families admit comparison by their values on all tests. -/
theorem mixedPrincipalChartComparison {D : StackInGroupoids.{0}}
    (X : Over S) (n : ℕ) (P : (markedMapSlicePseudofunctor X.hom n).ObjectProperty)
    [P.IsClosedUnderMapObj] {B : Scheme.{0}} (Y : Over B)
    (Q : (markedMapSlicePseudofunctor Y.hom n).ObjectProperty) [Q.IsClosedUnderMapObj]
    (G : Grp (Over S)) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) P.fullsubcategory)
    (hF : ∀ V, IsGroupoid (P.fullsubcategory.obj ⟨op V⟩))
    {J C : SchPseudofunctor.{0}} (z₀ : D.toSchPseudofunctor ⟶ J) (c₀ : J ⟶ C)
    (R₀ : C.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (t : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
    (u : ∀ x : D.toSchPseudofunctor.CoGrothendieck, x.base ⟶ t.fiber.E.left)
    (cover : (t.fiber.E ⊗ X).left ⟶ Y.left) :
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let z := map z₀
    let c := map c₀
    let W := c ⋙ R₀
    let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
    let E := torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    ∀ χ : (R₀ ⋙ Pseudofunctor.CoGrothendieck.forget _) ⋙ totalProj H ≅
        Pseudofunctor.CoGrothendieck.forget C,
    let a := Functor.isoWhiskerLeft (z ⋙ c) χ
    let ord := fun f : D.toSchPseudofunctor ⟶ sliceExtension P.fullsubcategory =>
      map f ⋙ sliceExtensionTotalComparison P.fullsubcategory
    let chart := fun (g : J ⟶ sliceExtension Q.fullsubcategory)
        (ρ : R ⟶ (Functor.const _).obj t) =>
      ∃ (f : D.toSchPseudofunctor ⟶ sliceExtension P.fullsubcategory)
        (s : (z ⋙ R) ⋙ Pseudofunctor.CoGrothendieck.forget H ⟶ (z ⋙ R) ⋙ E),
        s ≫ Functor.whiskerLeft (z ⋙ R) (torsorTotalProjection G) = 𝟙 _ ∧
        let GY := map (z₀ ≫ g) ⋙ sliceExtensionTotalComparison Q.fullsubcategory
        let GX := ord f
        ∃ (hx : ∀ x, (GX.obj x).base.left = x.base) (hy : ∀ x, (GY.obj x).base.left = x.base)
          (k : ∀ x, (GY.obj x).fiber.obj.of.obj.curve.total ≅ (GX.obj x).fiber.obj.of.obj.curve.total),
          MarkedMapTotalCurveNatural Q P GY GX k ∧
          ∀ x,
            let w := W.obj (z.obj x)
            let y := coherentEquivariantMap_at G A ((torsorTotalSpace G).obj w.base) w.base.base
              (s.app x) w.fiber
            let ξ := (GX.obj x).fiber.obj.of.obj
            let ζ := (GY.obj x).fiber.obj.of.obj
            (s.app x ≫ E.map (ρ.app (z.obj x))).left = a.hom.app x ≫ u x ∧
            (∃ e : (⟨w.base.base, y⟩ : P.fullsubcategory.CoGrothendieck) ≅ GX.obj x,
              e.hom.base.left = a.hom.app x ≫ eqToHom (hx x).symm) ∧
            (k x).hom ≫ ξ.curve.toBase = ζ.curve.toBase ≫ eqToHom ((hy x).trans (hx x).symm) ∧
            (∀ i, ζ.curve.marking i ≫ (k x).hom = eqToHom ((hy x).trans (hx x).symm) ≫ ξ.curve.marking i) ∧
            ∃ j : ξ.curve.total ⟶ (t.fiber.E ⊗ X).left,
              j ≫ (SemiCartesianMonoidalCategory.fst t.fiber.E X).left =
                ξ.curve.toBase ≫ eqToHom (hx x) ≫ u x ∧
              j ≫ (SemiCartesianMonoidalCategory.snd t.fiber.E X).left =
                ξ.map ≫ Limits.pullback.fst X.hom (GX.obj x).base.hom ∧
              ζ.map ≫ Limits.pullback.fst Y.hom (GY.obj x).base.hom = (k x).hom ≫ j ≫ cover
    (∀ f g, ∀ (hp : ∀ x, ((ord f).obj x).base.left = x.base)
        (hq : ∀ x, ((ord g).obj x).base.left = x.base),
      (∀ x, ∃ e : (ord f).obj x ≅ (ord g).obj x,
        e.hom.base.left = eqToHom ((hp x).trans (hq x).symm)) → Nonempty (f ≅ g)) →
    ∀ (g g' : J ⟶ sliceExtension Q.fullsubcategory) (ρ σ : R ⟶ (Functor.const _).obj t),
      chart g ρ → chart g' σ →
      ∀ (L : D.toSchPseudofunctor ⟶ D.toSchPseudofunctor), (∀ x, u ((map L).obj x) = u x) →
      ((L ≫ z₀ ≫ g) ≫ sliceToBase Q.fullsubcategory ≅ (z₀ ≫ g') ≫ sliceToBase Q.fullsubcategory) →
      (∀ x, ∃ i : c.obj (z.obj ((map L).obj x)) ≅ c.obj (z.obj x),
        i.hom.base = 𝟙 x.base ∧ (R₀.map i.hom).base ≫ σ.app (z.obj x) =
          ρ.app (z.obj ((map L).obj x))) →
      Nonempty ((L ≫ z₀ ≫ g) ≅ z₀ ≫ g') := by
  intro H z c W R E χ a ord chart natural g g' ρ σ
  rintro ⟨f, s, hs, hx, hy, k, nk, h⟩ ⟨f', s', hs', hx', hy', k', nk', h'⟩ L hu eg hi
  have point := mixedPrincipalOrdinary G A hF z₀ c₀ R₀ t u χ (ord f) (ord f') hx hx'
    ρ σ s s' hs hs' (fun x => ⟨(h x).1, (h x).2.1⟩)
    (fun x => ⟨(h' x).1, (h' x).2.1⟩) L hu hi
  have hf := natural (L ≫ f) f' (fun x => hx ((map L).obj x)) hx' point
  exact associatedFamily_iso_precomp t.fiber.E X n P Y cover Q L u f f' (z₀ ≫ g) (z₀ ≫ g')
    hu eg hx hx' hy hy' k k' hf nk nk' (fun x => (h x).2.2) (fun x => (h' x).2.2)

end HodgeAtoms
