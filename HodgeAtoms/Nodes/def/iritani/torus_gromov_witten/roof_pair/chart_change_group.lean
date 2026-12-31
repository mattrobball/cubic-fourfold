module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.principal_ordinary_along
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.chart_precomp_along
import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_natural.api
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.chart_extend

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

/-- A chart of an associated family for one group gives a chart of the transported family for
the group to which the torsors are extended. The ordinary family of the chart is unchanged. -/
theorem mixedPrincipalChart_changeGroup {D : StackInGroupoids.{0}}
    (X : Over S) (n : ℕ) (P : (markedMapSlicePseudofunctor X.hom n).ObjectProperty)
    [P.IsClosedUnderMapObj] {B B' : Scheme.{0}} (Y : Over B) (Y' : Over B')
    (Q : (markedMapSlicePseudofunctor Y.hom n).ObjectProperty) [Q.IsClosedUnderMapObj]
    (Q' : (markedMapSlicePseudofunctor Y'.hom n).ObjectProperty) [Q'.IsClosedUnderMapObj]
    (G H : Grp (Over S)) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) P.fullsubcategory)
    (A' : CoherentGroupPresheafAction (yonedaGrp.obj H) P.fullsubcategory)
    (hF : ∀ V, IsGroupoid (P.fullsubcategory.obj ⟨op V⟩))
    {J C C' : SchPseudofunctor.{0}} (z₀ : D.toSchPseudofunctor ⟶ J) (c : J ⟶ C) (c' : J ⟶ C')
    (R : C.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (R' : C'.CoGrothendieck ⥤ StackActionQuotientTotal H A')
    (t : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
    (t' : (quotientSlice H.X (Over.mk (𝟙 S))).CoGrothendieck)
    (u : ∀ x : D.toSchPseudofunctor.CoGrothendieck, x.base ⟶ t.fiber.E.left)
    (u' : ∀ x : D.toSchPseudofunctor.CoGrothendieck, x.base ⟶ t'.fiber.E.left)
    (l : t'.fiber.E ⟶ t.fiber.E) (hu : ∀ x, u x = u' x ≫ l.left)
    (cover : (t.fiber.E ⊗ X).left ⟶ Y.left) (cover' : (t'.fiber.E ⊗ X).left ⟶ Y'.left)
    (w : Y'.left ⟶ Y.left) (hw : cover' ≫ w = (l ▷ X).left ≫ cover)
    (χ : (R ⋙ Pseudofunctor.CoGrothendieck.forget _) ⋙ totalProj (quotientSlice G.X (Over.mk (𝟙 S))) ≅
      Pseudofunctor.CoGrothendieck.forget C)
    (χ' : (R' ⋙ Pseudofunctor.CoGrothendieck.forget _) ⋙
      totalProj (quotientSlice H.X (Over.mk (𝟙 S))) ≅ Pseudofunctor.CoGrothendieck.forget C')
    (m : ∀ x : J.CoGrothendieck, ((torsorTotalSpace H).obj ((map c' ⋙ R').obj x).base).X ⟶
      ((torsorTotalSpace G).obj ((map c ⋙ R).obj x).base).X)
    (hmχ : ∀ x, (m x).left ≫ ((map c ⋙ R).obj x).base.fiber.π.left ≫ χ.hom.app ((map c).obj x) =
      ((map c' ⋙ R').obj x).base.fiber.π.left ≫ χ'.hom.app ((map c').obj x))
    (hmn : ∀ {x y : J.CoGrothendieck} (f : x ⟶ y),
      ((torsorTotalSpace H).map ((map c' ⋙ R').map f).base).hom ≫ m y =
        m x ≫ ((torsorTotalSpace G).map ((map c ⋙ R).map f).base).hom)
    (hmv : ∀ x (V : Over S) (s : V ⟶ ((torsorTotalSpace H).obj ((map c' ⋙ R').obj x).base).X),
      Nonempty (coherentEquivariantMap_at H A' _ V s ((map c' ⋙ R').obj x).fiber ≅
        coherentEquivariantMap_at G A _ V (s ≫ m x) ((map c ⋙ R).obj x).fiber))
    (σ : (map c ⋙ R) ⋙ Pseudofunctor.CoGrothendieck.forget _ ⟶ (Functor.const _).obj t)
    (σ' : (map c' ⋙ R') ⋙ Pseudofunctor.CoGrothendieck.forget _ ⟶ (Functor.const _).obj t')
    (hσ : ∀ x, m x ≫ ((torsorTotalSpace G).map (σ.app x)).hom =
      ((torsorTotalSpace H).map (σ'.app x)).hom ≫ l)
    (g : J ⟶ sliceExtension Q'.fullsubcategory)
    (α : sliceExtension Q'.fullsubcategory ⟶ sliceExtension Q.fullsubcategory)
    (hb : ∀ x, ((map α ⋙ sliceExtensionTotalComparison Q.fullsubcategory).obj x).base.left =
      ((sliceExtensionTotalComparison Q'.fullsubcategory).obj x).base.left)
    (e : ∀ x, ((map α ⋙ sliceExtensionTotalComparison Q.fullsubcategory).obj x).fiber.obj.of.obj.curve.total ≅
      ((sliceExtensionTotalComparison Q'.fullsubcategory).obj x).fiber.obj.of.obj.curve.total)
    (hen : ∀ {x y} (f : x ⟶ y), markedMapTotalCurveMap Q
        ((map α ⋙ sliceExtensionTotalComparison Q.fullsubcategory).map f) ≫ (e y).hom =
      (e x).hom ≫ markedMapTotalCurveMap Q' ((sliceExtensionTotalComparison Q'.fullsubcategory).map f))
    (he : ∀ x,
      let ξ := ((sliceExtensionTotalComparison Q'.fullsubcategory).obj x).fiber.obj.of.obj
      let ζ := ((map α ⋙ sliceExtensionTotalComparison Q.fullsubcategory).obj x).fiber.obj.of.obj
      (e x).hom ≫ ξ.curve.toBase = ζ.curve.toBase ≫ eqToHom (hb x) ∧
      (∀ i, ζ.curve.marking i ≫ (e x).hom = eqToHom (hb x) ≫ ξ.curve.marking i) ∧
      ζ.map ≫ Limits.pullback.fst Y.hom
          ((map α ⋙ sliceExtensionTotalComparison Q.fullsubcategory).obj x).base.hom =
        (e x).hom ≫ ξ.map ≫ Limits.pullback.fst Y'.hom
          ((sliceExtensionTotalComparison Q'.fullsubcategory).obj x).base.hom ≫ w) :
    let chart := fun {B : Scheme.{0}} (Y : Over B)
        (Q : (markedMapSlicePseudofunctor Y.hom n).ObjectProperty) [Q.IsClosedUnderMapObj]
        (G : Grp (Over S)) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) P.fullsubcategory)
        {C : SchPseudofunctor.{0}} (c₀ : J ⟶ C) (R₀ : C.CoGrothendieck ⥤ StackActionQuotientTotal G A)
        (t : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
        (u : ∀ x : D.toSchPseudofunctor.CoGrothendieck, x.base ⟶ t.fiber.E.left)
        (cover : (t.fiber.E ⊗ X).left ⟶ Y.left)
        (χ : (R₀ ⋙ Pseudofunctor.CoGrothendieck.forget _) ⋙
          totalProj (quotientSlice G.X (Over.mk (𝟙 S))) ≅ Pseudofunctor.CoGrothendieck.forget C)
        (g : J ⟶ sliceExtension Q.fullsubcategory)
        (ρ : (map c₀ ⋙ R₀) ⋙ Pseudofunctor.CoGrothendieck.forget _ ⟶ (Functor.const _).obj t) =>
      let H := quotientSlice G.X (Over.mk (𝟙 S))
      let E := torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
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
    chart Y' Q' H A' c' R' t' u' cover' χ' g σ' → chart Y Q G A c R t u cover χ (g ≫ α) σ := by
  intro chart
  rintro ⟨f, s, hs, hx, hy, k, nk, h⟩
  have hf : map (z₀ ≫ g ≫ α) = map (z₀ ≫ g) ⋙ map α :=
    (congrArg map (strongTrans_vcomp_assoc z₀ g α).symm).trans
      (Pseudofunctor.CoGrothendieck.map_comp_eq (z₀ ≫ g) α)
  obtain ⟨s', hs', hy', k', nk', h'⟩ := principalChart_extend X n P Y Y' Q Q' G H A A' hF (map z₀)
    (map c ⋙ R) (map c' ⋙ R') t t' (fun x => x.base) u u' l hu cover cover' w hw
    (fun x => χ.hom.app ((map c).obj ((map z₀).obj x))) (fun x => inferInstance)
    (fun x => χ'.hom.app ((map c').obj ((map z₀).obj x))) (fun x => inferInstance)
    m (fun x => hmχ _) hmn hmv (fun x => σ.app x) (fun x => σ'.app x) hσ
    (map f ⋙ sliceExtensionTotalComparison P.fullsubcategory)
    ((map (z₀ ≫ g) ⋙ map α) ⋙ sliceExtensionTotalComparison Q.fullsubcategory)
    (map (z₀ ≫ g) ⋙ sliceExtensionTotalComparison Q'.fullsubcategory)
    (fun x => hb _) (fun x => e ((map (z₀ ≫ g)).obj x))
    ((markedMapTotalCurveNatural_iff _ _ _ _ _).mpr fun x y a => hen ((map (z₀ ≫ g)).map a))
    (fun x => he _) hx ⟨s, hs, hy, k, nk, h⟩
  dsimp only [chart]
  rw [hf]
  exact ⟨f, s', hs', hx, hy', k', nk', h'⟩

end HodgeAtoms
