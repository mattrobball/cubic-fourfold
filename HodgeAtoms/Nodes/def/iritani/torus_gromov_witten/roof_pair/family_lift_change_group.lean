module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.family_lift_general
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.change_group_total

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open CategoryTheory.Pseudofunctor.CoGrothendieck (map)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
attribute [local irreducible] stackActionQuotientSlicePresentation sliceExtension
  sliceExtensionTotalComparison

local notation "S" => Spec (CommRingCat.of ℂ)

/-- The lift of a natural family along a change of group on the quotients of a stack of marked maps,
for general groups. Suppose torsor maps over a map of bases lift to the second space, and lifts
extend to the covers. Then charts of a family on the first space and of one on the second give a
map of the spaces over the change of group map, which carries the second family to the transport of
the first one over the covers. -/
theorem mixedFamily_lift_of_changeGroup {D D' : StackInGroupoids.{0}}
    (X : Over S) (n : ℕ) (P : (markedMapSlicePseudofunctor X.hom n).ObjectProperty)
    [P.IsClosedUnderMapObj]
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (P.fullsubcategory.obj ⟨U⟩))
    (hs : P.fullsubcategory.IsStack (Scheme.fppfTopology.over S))
    (G H : Grp (Over S)) [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom] (A : CoherentGroupPresheafAction (yonedaGrp.obj G) P.fullsubcategory)
    (A' : CoherentGroupPresheafAction (yonedaGrp.obj H) P.fullsubcategory)
    (φ : H ⟶ G)
    (κ : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G)
      (stackActionQuotientSliceStack G (⟨P.fullsubcategory, hF, hs⟩ : FppfSliceStack S) A).val).action)
    (hκ : IsTorsorQuotientCoconeEvaluationId G (⟨P.fullsubcategory, hF, hs⟩ : FppfSliceStack S)
      (stackActionQuotientSliceStack G (⟨P.fullsubcategory, hF, hs⟩ : FppfSliceStack S) A) A κ (𝟙 _))
    (hR : A' = A.restrictGroup (yonedaGrp.map φ))
    (δ : StackOver.Hom (stackActionQuotient H (⟨P.fullsubcategory, hF, hs⟩ : FppfSliceStack S) A')
      (stackActionQuotient G (⟨P.fullsubcategory, hF, hs⟩ : FppfSliceStack S) A))
    (hδ : HEq δ (stackActionQuotientChangeGroupMap G φ (⟨P.fullsubcategory, hF, hs⟩ : FppfSliceStack S) A κ))
    {J J' : SchPseudofunctor.{0}} (z₀ : D.toSchPseudofunctor ⟶ J)
    (z₁ : D'.toSchPseudofunctor ⟶ J')
    (c₁ : J' ⟶ (stackActionQuotient G (⟨P.fullsubcategory, hF, hs⟩ : FppfSliceStack S) A).X.toSchPseudofunctor)
    (c' : J ⟶ (stackActionQuotient H (⟨P.fullsubcategory, hF, hs⟩ : FppfSliceStack S) A').X.toSchPseudofunctor)
    (h : J ⟶ (stackActionQuotient G (⟨P.fullsubcategory, hF, hs⟩ : FppfSliceStack S) A).X.toSchPseudofunctor)
    (hh : h = c' ≫ δ.left)
    (R : (stackActionQuotient G (⟨P.fullsubcategory, hF, hs⟩ : FppfSliceStack S) A).X.toSchPseudofunctor.CoGrothendieck ⥤
      StackActionQuotientTotal G A)
    (hWG : R = sliceExtensionTotalComparison
        (stackActionQuotientSlicePresentation G (⟨P.fullsubcategory, hF, hs⟩ : FppfSliceStack S) A).1 ⋙
      (stackActionQuotientSlicePresentation G (⟨P.fullsubcategory, hF, hs⟩ : FppfSliceStack S) A).2.val.functor)
    (R' : (stackActionQuotient H (⟨P.fullsubcategory, hF, hs⟩ : FppfSliceStack S) A').X.toSchPseudofunctor.CoGrothendieck ⥤
      StackActionQuotientTotal H A')
    (hWH : R' = sliceExtensionTotalComparison
        (stackActionQuotientSlicePresentation H (⟨P.fullsubcategory, hF, hs⟩ : FppfSliceStack S) A').1 ⋙
      (stackActionQuotientSlicePresentation H (⟨P.fullsubcategory, hF, hs⟩ : FppfSliceStack S) A').2.val.functor)
    (t : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
    (t' : (quotientSlice H.X (Over.mk (𝟙 S))).CoGrothendieck)
    (Y : Over t.base.left) (Y' : Over t'.base.left)
    (Q : (markedMapSlicePseudofunctor Y.hom n).ObjectProperty) [Q.IsClosedUnderMapObj]
    (Q' : (markedMapSlicePseudofunctor Y'.hom n).ObjectProperty) [Q'.IsClosedUnderMapObj]
    (pr : ∀ x : J.CoGrothendieck, x.base ⟶ t'.base.left)
    (pr₁ : ∀ x : J'.CoGrothendieck, x.base ⟶ t.base.left)
    (u' : ∀ x : D.toSchPseudofunctor.CoGrothendieck, x.base ⟶ t'.fiber.E.left)
    (v : ∀ x : D'.toSchPseudofunctor.CoGrothendieck, x.base ⟶ t.fiber.E.left)
    (l : ((torsorTotalSpace H).obj t').X ⟶ ((torsorTotalSpace G).obj t).X)
    (b₀ : t'.base.left ⟶ t.base.left) (hl : l.left ≫ t.fiber.π.left = t'.fiber.π.left ≫ b₀)
    (hla : (φ.hom.hom ⊗ₘ l) ≫ ((torsorTotalSpace G).obj t).mod.smul =
      ((torsorTotalSpace H).obj t').mod.smul ≫ l)
    (cover : (t.fiber.E ⊗ X).left ⟶ Y.left) (cover' : (t'.fiber.E ⊗ X).left ⟶ Y'.left)
    (w : Y'.left ⟶ Y.left) (hw : cover' ≫ w = ((show t'.fiber.E ⟶ t.fiber.E from l) ▷ X).left ≫ cover)
    (χ : (R ⋙ Pseudofunctor.CoGrothendieck.forget _) ⋙ totalProj (quotientSlice G.X (Over.mk (𝟙 S))) ≅
      Pseudofunctor.CoGrothendieck.forget _)
    (χ' : (R' ⋙ Pseudofunctor.CoGrothendieck.forget _) ⋙
      totalProj (quotientSlice H.X (Over.mk (𝟙 S))) ≅ Pseudofunctor.CoGrothendieck.forget _)
    (hχ : ∀ x, ∃ h, χ.hom.app x = eqToHom h) (hχ' : ∀ x, ∃ h, χ'.hom.app x = eqToHom h)
    (sA : J ⟶ (schemeStack t'.base.left).toSchPseudofunctor)
    (sB : J' ⟶ (schemeStack t.base.left).toSchPseudofunctor)
    (hlift : ∀ ρ : (map c₁ ⋙ R) ⋙ Pseudofunctor.CoGrothendieck.forget _ ⟶ (Functor.const _).obj t,
      (∀ x, (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).IsHomLift (pr₁ x) (ρ.app x)) →
      ∀ τ : (map h ⋙ R) ⋙ Pseudofunctor.CoGrothendieck.forget _ ⟶ (Functor.const _).obj t,
      (∀ x, (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).IsHomLift (pr x ≫ b₀) (τ.app x)) →
      ∃ f : J ⟶ J', Nonempty (f ≫ c₁ ≅ h) ∧ f ≫ sB = sA ≫ schemeStackMap b₀ ∧
        ∀ x, ∃ i : (map c₁).obj ((map f).obj x) ≅ (map h).obj x,
          i.hom.base = 𝟙 x.base ∧ (R.map i.hom).base ≫ τ.app x = ρ.app ((map f).obj x))
    (hcov : ∀ f : J ⟶ J', f ≫ sB = sA ≫ schemeStackMap b₀ →
      ∃ Λ : D.toSchPseudofunctor ⟶ D'.toSchPseudofunctor, Λ ≫ z₁ = z₀ ≫ f ∧
        ∀ x, v ((map Λ).obj x) = u' x ≫ l.left)
    (g : J ⟶ sliceExtension Q'.fullsubcategory) (g₁ : J' ⟶ sliceExtension Q.fullsubcategory)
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
          ((sliceExtensionTotalComparison Q'.fullsubcategory).obj x).base.hom ≫ w)
    (hg : Nonempty ((g ≫ sliceToBase Q'.fullsubcategory) ≅ sA))
    (hg₁ : Nonempty ((g₁ ≫ sliceToBase Q.fullsubcategory) ≅ sB))
    (hbase : Nonempty ((α ≫ sliceToBase Q.fullsubcategory) ≅
      sliceToBase Q'.fullsubcategory ≫ schemeStackMap b₀)) :
    let chart := fun {D : StackInGroupoids.{0}} {J : SchPseudofunctor.{0}} (z₀ : D.toSchPseudofunctor ⟶ J)
        {B : Scheme.{0}} (Y : Over B)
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
    (∀ f g : D.toSchPseudofunctor ⟶ sliceExtension P.fullsubcategory,
      ∀ (hp : ∀ x, ((map f ⋙ sliceExtensionTotalComparison P.fullsubcategory).obj x).base.left = x.base)
        (hq : ∀ x, ((map g ⋙ sliceExtensionTotalComparison P.fullsubcategory).obj x).base.left = x.base),
      (∀ x, ∃ e : (map f ⋙ sliceExtensionTotalComparison P.fullsubcategory).obj x ≅
          (map g ⋙ sliceExtensionTotalComparison P.fullsubcategory).obj x,
        e.hom.base.left = eqToHom ((hp x).trans (hq x).symm)) → Nonempty (f ≅ g)) →
    (∃ ρ : (map c' ⋙ R') ⋙ Pseudofunctor.CoGrothendieck.forget _ ⟶ (Functor.const _).obj t',
      (∀ x, (totalProj (quotientSlice H.X (Over.mk (𝟙 S)))).IsHomLift (pr x) (ρ.app x)) ∧
      chart z₀ Y' Q' H A' c' R' t' u' cover' χ' g ρ) →
    (∃ ρ : (map c₁ ⋙ R) ⋙ Pseudofunctor.CoGrothendieck.forget _ ⟶ (Functor.const _).obj t,
      (∀ x, (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).IsHomLift (pr₁ x) (ρ.app x)) ∧
      chart z₁ Y Q G A c₁ R t v cover χ g₁ ρ) →
    ∃ (f : J ⟶ J') (Λ : D.toSchPseudofunctor ⟶ D'.toSchPseudofunctor),
      Nonempty (f ≫ c₁ ≅ c' ≫ δ.left) ∧ f ≫ sB = sA ≫ schemeStackMap b₀ ∧
      Λ ≫ z₁ = z₀ ≫ f ∧ Nonempty (Λ ≫ z₁ ≫ g₁ ≅ z₀ ≫ g ≫ α) := by
  exact mixedFamily_lift_of_torsorLift X n P G H A A' (fun V => hF (op V)) φ.hom.hom z₀ z₁ c₁ c'
    δ.left h hh R R' t t' Y Y' Q Q' pr pr₁ u' v l b₀ hl hla cover cover' w hw χ χ' hχ hχ'
    (changeGroupMap_total φ (⟨P.fullsubcategory, hF, hs⟩ : FppfSliceStack S) A κ hκ A' hR δ hδ R' hWH R hWG
      (fun x => χ'.hom.app x) hχ' (fun x => χ.hom.app x) hχ)
    sA sB hlift hcov g g₁ α hb e hen he hg hg₁ hbase

end HodgeAtoms
