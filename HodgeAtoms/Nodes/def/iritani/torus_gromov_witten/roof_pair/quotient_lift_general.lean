module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.change_group_lift
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.principal_lift
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.family_lift_change_group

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
local notation "GT(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

/-- A map of mixed spaces over a map of the bases lifts to the principal covers, with the
coordinates in the free loci given as functions on tests. -/
theorem exists_principalCover_lift_coordinates {m r : ℕ} {v d v' d' : ℤ}
    (a : EdidinGrahamStablePair (K := ℂ) m v d) (b : EdidinGrahamStablePair (K := ℂ) r v' d')
    {Q Q' : StackOver S}
    (p : StackOver.Hom Q (quotientStackOver (Grp.X GT(m)) (Over.mk (𝟙 S))))
    (q : StackOver.Hom Q' (quotientStackOver (Grp.X GT(r)) (Over.mk (𝟙 S))))
    (l : a.pair.torsorObject.E ⟶ b.pair.torsorObject.E)
    (b₀ : a.pair.quotient.left ⟶ b.pair.quotient.left)
    (hl : l.left ≫ b.pair.torsorObject.π.left = a.pair.torsorObject.π.left ≫ b₀)
    (u : ∀ x : (a.principalCover p).X.toSchPseudofunctor.CoGrothendieck,
      x.base ⟶ a.pair.torsorObject.E.left) (hu : u = fun x => x.fiber.snd.down.as)
    (w : ∀ x : (b.principalCover q).X.toSchPseudofunctor.CoGrothendieck,
      x.base ⟶ b.pair.torsorObject.E.left) (hw : w = fun x => x.fiber.snd.down.as)
    (g : (a.mixed p).X.toSchPseudofunctor ⟶ (b.mixed q).X.toSchPseudofunctor)
    (hg : g ≫ (StackOver.twoFibreProductSnd q b.classifying).left =
      (StackOver.twoFibreProductSnd p a.classifying).left ≫ schemeStackMap b₀) :
    ∃ Λ : (a.principalCover p).X.toSchPseudofunctor ⟶ (b.principalCover q).X.toSchPseudofunctor,
      Λ ≫ (b.principalProjection q).left = (a.principalProjection p).left ≫ g ∧
      ∀ x, w ((map Λ).obj x) = u x ≫ l.left := by
  subst hu hw
  exact exists_principalCover_lift a b p q l b₀ hl g hg

/-- The change of group map on the quotients of a stack of marked maps lifts to the mixed spaces of
two good pairs, and over the principal covers this lift carries the second natural family to the
transport of the first one. -/
theorem mixedFamily_changeGroup_lift {m r : ℕ} {v d v' d' : ℤ}
    (X : Over S) (n : ℕ) (P : (markedMapSlicePseudofunctor X.hom n).ObjectProperty)
    [P.IsClosedUnderMapObj]
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (P.fullsubcategory.obj ⟨U⟩))
    (hs : P.fullsubcategory.IsStack (Scheme.fppfTopology.over S))
    (A : CoherentGroupPresheafAction (yonedaGrp.obj GT(r)) P.fullsubcategory)
    (R₁ : CoherentGroupPresheafAction (yonedaGrp.obj GT(m)) P.fullsubcategory)
    (a : EdidinGrahamStablePair (K := ℂ) m v d) (b : EdidinGrahamStablePair (K := ℂ) r v' d')
    (φ : GT(m) ⟶ GT(r))
    (κ : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj GT(r))
      (stackActionQuotientSliceStack GT(r) (⟨P.fullsubcategory, hF, hs⟩ : FppfSliceStack S) A).val).action)
    (hκ : IsTorsorQuotientCoconeEvaluationId GT(r) (⟨P.fullsubcategory, hF, hs⟩ : FppfSliceStack S) (stackActionQuotientSliceStack GT(r) (⟨P.fullsubcategory, hF, hs⟩ : FppfSliceStack S) A) A κ (𝟙 _))
    (hR : R₁ = A.restrictGroup (yonedaGrp.map φ))
    (δ : StackOver.Hom (stackActionQuotient GT(m) (⟨P.fullsubcategory, hF, hs⟩ : FppfSliceStack S) R₁) (stackActionQuotient GT(r) (⟨P.fullsubcategory, hF, hs⟩ : FppfSliceStack S) A))
    (hδ : HEq δ (stackActionQuotientChangeGroupMap GT(r) φ (⟨P.fullsubcategory, hF, hs⟩ : FppfSliceStack S) A κ))
    (l : a.pair.torsorObject.E ⟶ b.pair.torsorObject.E)
    (b₀ : a.pair.quotient.left ⟶ b.pair.quotient.left)
    (hb₀ : b₀ ≫ b.pair.quotient.hom = a.pair.quotient.hom)
    (hl : l.left ≫ b.pair.torsorObject.π.left = a.pair.torsorObject.π.left ≫ b₀)
    (hla : (φ.hom.hom ⊗ₘ (show ((torsorTotalSpace GT(m)).obj ⟨a.pair.quotient, a.pair.torsorObject⟩).X ⟶
        ((torsorTotalSpace GT(r)).obj ⟨b.pair.quotient, b.pair.torsorObject⟩).X from l)) ≫
          ((torsorTotalSpace GT(r)).obj ⟨b.pair.quotient, b.pair.torsorObject⟩).mod.smul =
      ((torsorTotalSpace GT(m)).obj ⟨a.pair.quotient, a.pair.torsorObject⟩).mod.smul ≫ l)
    (WH : (stackActionQuotient GT(m) (⟨P.fullsubcategory, hF, hs⟩ : FppfSliceStack S) R₁).X.toSchPseudofunctor.CoGrothendieck ⥤
      StackActionQuotientTotal GT(m) R₁)
    (hWH : WH = sliceExtensionTotalComparison (stackActionQuotientSlicePresentation GT(m) (⟨P.fullsubcategory, hF, hs⟩ : FppfSliceStack S) R₁).1 ⋙
      (stackActionQuotientSlicePresentation GT(m) (⟨P.fullsubcategory, hF, hs⟩ : FppfSliceStack S) R₁).2.val.functor)
    (WG : (stackActionQuotient GT(r) (⟨P.fullsubcategory, hF, hs⟩ : FppfSliceStack S) A).X.toSchPseudofunctor.CoGrothendieck ⥤
      StackActionQuotientTotal GT(r) A)
    (hWG : WG = sliceExtensionTotalComparison (stackActionQuotientSlicePresentation GT(r) (⟨P.fullsubcategory, hF, hs⟩ : FppfSliceStack S) A).1 ⋙
      (stackActionQuotientSlicePresentation GT(r) (⟨P.fullsubcategory, hF, hs⟩ : FppfSliceStack S) A).2.val.functor)
    (χ' : (WH ⋙ CoGrothendieck.forget _) ⋙ totalProj (quotientSlice (GT(m)).X (Over.mk (𝟙 S))) ≅
      CoGrothendieck.forget _) (hχ' : ∀ x, ∃ h, χ'.hom.app x = eqToHom h)
    (χ : (WG ⋙ CoGrothendieck.forget _) ⋙ totalProj (quotientSlice (GT(r)).X (Over.mk (𝟙 S))) ≅
      CoGrothendieck.forget _) (hχ : ∀ x, ∃ h, χ.hom.app x = eqToHom h)
    (Y' : Over a.pair.quotient.left) (Y : Over b.pair.quotient.left)
    (Q : (markedMapSlicePseudofunctor Y.hom n).ObjectProperty) [Q.IsClosedUnderMapObj]
    (Q' : (markedMapSlicePseudofunctor Y'.hom n).ObjectProperty) [Q'.IsClosedUnderMapObj]
    (cover : (b.pair.torsorObject.E ⊗ X).left ⟶ Y.left)
    (cover' : (a.pair.torsorObject.E ⊗ X).left ⟶ Y'.left)
    (w : Y'.left ⟶ Y.left) (hw : cover' ≫ w = (l ▷ X).left ≫ cover)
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
    (hbase : (α ≫ sliceToBase Q.fullsubcategory) ≅ sliceToBase Q'.fullsubcategory ≫ schemeStackMap b₀) :
    let p := stackActionQuotientForget GT(m) (⟨P.fullsubcategory, hF, hs⟩ : FppfSliceStack S) R₁
    let q := stackActionQuotientForget GT(r) (⟨P.fullsubcategory, hF, hs⟩ : FppfSliceStack S) A
    let bmA := (StackOver.twoFibreProductSnd p a.classifying).left
    let bmB := (StackOver.twoFibreProductSnd q b.classifying).left
    let D := (a.principalCover p).X
    let D' := (b.principalCover q).X
    let zA := (a.principalProjection p).left
    let zB := (b.principalProjection q).left
    let cA := (a.toQuotient p).left
    let cB := (b.toQuotient q).left
    let tH : (quotientSlice (GT(m)).X (Over.mk (𝟙 S))).CoGrothendieck :=
      ⟨a.pair.quotient, a.pair.torsorObject⟩
    let tG : (quotientSlice (GT(r)).X (Over.mk (𝟙 S))).CoGrothendieck :=
      ⟨b.pair.quotient, b.pair.torsorObject⟩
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
    (∀ L : StackOver.Hom (b.mixed q) (b.mixed q),
      L.left.vcomp (StackOver.twoFibreProductFst q b.classifying).left =
        (StackOver.twoFibreProductFst q b.classifying).left →
      L.left.vcomp bmB = bmB → L.left.IsFiberwiseEquiv) →
    (∀ f g : D.toSchPseudofunctor ⟶ sliceExtension P.fullsubcategory,
      ∀ (hp : ∀ x, ((map f ⋙ sliceExtensionTotalComparison P.fullsubcategory).obj x).base.left = x.base)
        (hq : ∀ x, ((map g ⋙ sliceExtensionTotalComparison P.fullsubcategory).obj x).base.left = x.base),
      (∀ x, ∃ e : (map f ⋙ sliceExtensionTotalComparison P.fullsubcategory).obj x ≅
          (map g ⋙ sliceExtensionTotalComparison P.fullsubcategory).obj x,
        e.hom.base.left = eqToHom ((hp x).trans (hq x).symm)) → Nonempty (f ≅ g)) →
    ∀ (g : (a.mixed p).X.toSchPseudofunctor ⟶ sliceExtension Q'.fullsubcategory)
      (g₁ : (b.mixed q).X.toSchPseudofunctor ⟶ sliceExtension Q.fullsubcategory),
      Nonempty ((g ≫ sliceToBase Q'.fullsubcategory) ≅ bmA) →
      Nonempty ((g₁ ≫ sliceToBase Q.fullsubcategory) ≅ bmB) →
      (∃ ρ : (map cA ⋙ WH) ⋙ CoGrothendieck.forget _ ⟶ (Functor.const _).obj tH,
        (∀ x, (totalProj (quotientSlice (GT(m)).X (Over.mk (𝟙 S)))).IsHomLift
          (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as) (ρ.app x)) ∧
        chart (D := D) zA Y' Q' GT(m) R₁ cA WH tH (fun x => x.fiber.snd.down.as) cover' χ' g ρ) →
      (∃ ρ : (map cB ⋙ WG) ⋙ CoGrothendieck.forget _ ⟶ (Functor.const _).obj tG,
        (∀ x, (totalProj (quotientSlice (GT(r)).X (Over.mk (𝟙 S)))).IsHomLift
          (show x.base ⟶ b.pair.quotient.left from x.fiber.snd.down.as) (ρ.app x)) ∧
        chart (D := D') zB Y Q GT(r) A cB WG tG (fun x => x.fiber.snd.down.as) cover χ g₁ ρ) →
      ∃ (f : (a.mixed p).X.toSchPseudofunctor ⟶ (b.mixed q).X.toSchPseudofunctor)
        (Λ : D.toSchPseudofunctor ⟶ D'.toSchPseudofunctor),
        Nonempty (f ≫ cB ≅ cA ≫ δ.left) ∧ f ≫ bmB = bmA ≫ schemeStackMap b₀ ∧
        Λ ≫ zB = zA ≫ f ∧ Nonempty (Λ ≫ zB ≫ g₁ ≅ zA ≫ g ≫ α) := by
  intro p q bmA bmB D D' zA zB cA cB tH tG chart twist natural g g₁ ha hb₁ hΦ hΨ
  let h : StackOver.Hom (a.mixed p) (stackActionQuotient GT(r) (⟨P.fullsubcategory, hF, hs⟩ : FppfSliceStack S) A) :=
    @CategoryStruct.comp (Over (schemeStack S)) _ (a.mixed p).toOver
      (stackActionQuotient GT(m) (⟨P.fullsubcategory, hF, hs⟩ : FppfSliceStack S) R₁).toOver
      (stackActionQuotient GT(r) (⟨P.fullsubcategory, hF, hs⟩ : FppfSliceStack S) A).toOver (a.toQuotient p) δ
  exact mixedFamily_lift_of_changeGroup (D := D) (D' := D') X n P hF hs GT(r) GT(m) A R₁
    φ κ hκ hR δ hδ zA zB cB cA h.left rfl WG hWG WH hWH tG tH Y Y' Q Q'
    (fun x => x.fiber.snd.down.as) (fun x => x.fiber.snd.down.as)
    (fun x => x.fiber.snd.down.as) (fun x => x.fiber.snd.down.as) l b₀ hl hla
    cover cover' w hw χ χ' hχ hχ'
    bmA bmB (exists_mixedLift_over a b p (⟨P.fullsubcategory, hF, hs⟩ : FppfSliceStack S) A b₀ hb₀ WG hWG h twist)
    (exists_principalCover_lift_coordinates a b p q l b₀ hl _ rfl _ rfl)
    g g₁ α hb e hen he ha hb₁ ⟨hbase⟩ natural hΦ hΨ

end HodgeAtoms
