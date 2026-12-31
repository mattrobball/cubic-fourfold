module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.principal_ordinary_along
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.chart_precomp_along
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.change_group_torsor
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.family_change_group
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.principal_lift

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonoidalCategory MonObj
open Pseudofunctor.CoGrothendieck (map)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
attribute [local irreducible] sliceExtension sliceExtensionTotalComparison

local notation "S" => Spec (CommRingCat.of ℂ)

/-- Moving the source of an isomorphism along an equality of objects keeps its alignment with
a natural map to a constant functor. -/
theorem align_of_eq {J C T : Type*} [Category* J] [Category* C] [Category* T] (K : J ⥤ C) (R : C ⥤ T)
    {t : T} (ρ : K ⋙ R ⟶ (Functor.const _).obj t) {y y' : J} (h : y = y') {z : C} (i : K.obj y' ≅ z)
    (s : R.obj z ⟶ t) (hs : R.map i.hom ≫ s = ρ.app y') :
    R.map (eqToIso (congrArg K.obj h) ≪≫ i).hom ≫ s = ρ.app y := by
  subst h
  simpa using hs

/-- The base of a morphism of total categories given by an equality of objects. -/
theorem coGrothendieck_eqToHom_base {F : SchPseudofunctor.{0}} {x y : F.CoGrothendieck} (h : x = y) :
    (eqToHom h).base = eqToHom (congrArg (·.base) h) := by
  subst h
  rfl

/-- General form of the lift of a natural family along a change of group. Suppose the torsors
classified by two quotients are related by the change of group, that torsor maps over a map of bases
lift to the second mixed space, and that lifts extend to the principal covers. Then a chart of a
family on the first space and a chart of a family on the second give a lift between the spaces
which carries the second family to the transport of the first one over the principal covers. -/
theorem mixedFamily_lift_of_torsorLift {D D' : StackInGroupoids.{0}}
    (X : Over S) (n : ℕ) (P : (markedMapSlicePseudofunctor X.hom n).ObjectProperty)
    [P.IsClosedUnderMapObj]
    (G H : Grp (Over S)) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) P.fullsubcategory)
    (A' : CoherentGroupPresheafAction (yonedaGrp.obj H) P.fullsubcategory)
    (hF : ∀ V, IsGroupoid (P.fullsubcategory.obj ⟨op V⟩)) (φ : H.X ⟶ G.X)
    {J J' C C' : SchPseudofunctor.{0}} (z₀ : D.toSchPseudofunctor ⟶ J)
    (z₁ : D'.toSchPseudofunctor ⟶ J') (c₁ : J' ⟶ C) (c' : J ⟶ C') (δ : C' ⟶ C)
    (h : J ⟶ C) (hh : h = c' ≫ δ)
    (R : C.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (R' : C'.CoGrothendieck ⥤ StackActionQuotientTotal H A')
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
    (hla : (φ ⊗ₘ l) ≫ ((torsorTotalSpace G).obj t).mod.smul =
      ((torsorTotalSpace H).obj t').mod.smul ≫ l)
    (cover : (t.fiber.E ⊗ X).left ⟶ Y.left) (cover' : (t'.fiber.E ⊗ X).left ⟶ Y'.left)
    (w : Y'.left ⟶ Y.left) (hw : cover' ≫ w = ((show t'.fiber.E ⟶ t.fiber.E from l) ▷ X).left ≫ cover)
    (χ : (R ⋙ Pseudofunctor.CoGrothendieck.forget _) ⋙ totalProj (quotientSlice G.X (Over.mk (𝟙 S))) ≅
      Pseudofunctor.CoGrothendieck.forget C)
    (χ' : (R' ⋙ Pseudofunctor.CoGrothendieck.forget _) ⋙
      totalProj (quotientSlice H.X (Over.mk (𝟙 S))) ≅ Pseudofunctor.CoGrothendieck.forget C')
    (hχ : ∀ x, ∃ h, χ.hom.app x = eqToHom h) (hχ' : ∀ x, ∃ h, χ'.hom.app x = eqToHom h)
    (hm : let EH := fun x => (torsorTotalSpace H).obj (R'.obj x).base
      let EG := fun x => (torsorTotalSpace G).obj (R.obj ((map δ).obj x)).base
      ∃ m : ∀ x, (EH x).X ⟶ (EG x).X,
        (∀ x, (m x).left ≫ (R.obj ((map δ).obj x)).base.fiber.π.left ≫ χ.hom.app ((map δ).obj x) =
          (R'.obj x).base.fiber.π.left ≫ χ'.hom.app x) ∧
        (∀ x, (φ ⊗ₘ m x) ≫ (EG x).mod.smul = (EH x).mod.smul ≫ m x) ∧
        (∀ {x y} (f : x ⟶ y), ((torsorTotalSpace H).map (R'.map f).base).hom ≫ m y =
          m x ≫ ((torsorTotalSpace G).map (R.map ((map δ).map f)).base).hom) ∧
        (∀ x (V : Over S) (s : V ⟶ (EH x).X),
          Nonempty (coherentEquivariantMap_at H A' (EH x) V s (R'.obj x).fiber ≅
            coherentEquivariantMap_at G A (EG x) V (s ≫ m x) (R.obj ((map δ).obj x)).fiber)))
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
      Nonempty (f ≫ c₁ ≅ c' ≫ δ) ∧ f ≫ sB = sA ≫ schemeStackMap b₀ ∧
      Λ ≫ z₁ = z₀ ≫ f ∧ Nonempty (Λ ≫ z₁ ≫ g₁ ≅ z₀ ≫ g ≫ α) := by
  intro chart natural hΦ hΨ
  obtain ⟨ρ', hρ', ch'⟩ := hΦ
  obtain ⟨ρ, hρ, ch⟩ := hΨ
  obtain ⟨m, hmb, hma, hmn, hmv⟩ := hm
  obtain ⟨m₁, τ, htb, hn, htv, hτ, hτl⟩ := exists_changeGroup_torsorLift G H φ c' δ h hh R' R
    (fun x => χ'.hom.app x) hχ' (fun x => χ.hom.app x) hχ m hmb hma hmn hmv t' t ρ' pr hρ' l b₀ hl hla
  obtain ⟨f, hi, hfb, hf⟩ := hlift ρ hρ τ hτl
  obtain ⟨Λ, hΛ, hΛu⟩ := hcov f hfb
  obtain ⟨ia⟩ := hg
  obtain ⟨ib⟩ := hg₁
  obtain ⟨ic⟩ := hbase
  have eg := family_base_iso z₀ z₁ Λ g g₁ α _ _ _ _ _ f ia ib ic hΛ hfb
  have align : ∀ x, ∃ i : (map c₁).obj ((map z₁).obj ((map Λ).obj x)) ≅ (map h).obj ((map z₀).obj x),
      i.hom.base = 𝟙 x.base ∧ (R.map i.hom).base ≫ τ.app ((map z₀).obj x) =
        ρ.app ((map z₁).obj ((map Λ).obj x)) := by
    intro x
    obtain ⟨i, hi₁, hi₂⟩ := hf ((map z₀).obj x)
    have hx : (map z₁).obj ((map Λ).obj x) = (map f).obj ((map z₀).obj x) :=
      congrArg (fun k : D.toSchPseudofunctor ⟶ J' => (map k).obj x) hΛ
    refine ⟨eqToIso (congrArg (map c₁).obj hx) ≪≫ i, ?_,
      align_of_eq (map c₁) (R ⋙ Pseudofunctor.CoGrothendieck.forget _) ρ hx i _ hi₂⟩
    change (eqToHom (congrArg (map c₁).obj hx)).base ≫ i.hom.base = _
    rw [coGrothendieck_eqToHom_base, hi₁]
    exact Category.comp_id _
  have cmp := mixedFamilyIso_changeGroup X n P Y Y' Q Q' G H A A' hF z₀ z₁ h c₁ c' R R' t t'
    u' v l cover cover' w hw χ χ' m₁ htb hn htv τ ρ' hτ ρ g g₁ α hb e hen he Λ hΛu eg align
    natural ch' ch
  obtain ⟨hi⟩ := hi
  exact ⟨f, Λ, ⟨hi ≪≫ eqToIso hh⟩, hfb, hΛ, cmp⟩

end HodgeAtoms
