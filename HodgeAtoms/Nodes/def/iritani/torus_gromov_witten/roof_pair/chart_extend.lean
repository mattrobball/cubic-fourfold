module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.principal_ordinary_along
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.chart_precomp_along
import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_natural.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.section_extend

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

/-- Natural identifications of curves compose. -/
theorem markedMapTotalCurveNatural_comp {𝒟 : Type 1} [Category.{0} 𝒟]
    {B V B₁ V₁ B₂ V₂ : Scheme.{0}} {s : V ⟶ B} {s₁ : V₁ ⟶ B₁} {s₂ : V₂ ⟶ B₂} {n : ℕ}
    (P : (markedMapSlicePseudofunctor s n).ObjectProperty) [P.IsClosedUnderMapObj]
    (P₁ : (markedMapSlicePseudofunctor s₁ n).ObjectProperty) [P₁.IsClosedUnderMapObj]
    (P₂ : (markedMapSlicePseudofunctor s₂ n).ObjectProperty) [P₂.IsClosedUnderMapObj]
    (F : 𝒟 ⥤ P.fullsubcategory.CoGrothendieck) (F₁ : 𝒟 ⥤ P₁.fullsubcategory.CoGrothendieck)
    (F₂ : 𝒟 ⥤ P₂.fullsubcategory.CoGrothendieck)
    (e : ∀ x, (F.obj x).fiber.obj.of.obj.curve.total ≅ (F₁.obj x).fiber.obj.of.obj.curve.total)
    (k : ∀ x, (F₁.obj x).fiber.obj.of.obj.curve.total ≅ (F₂.obj x).fiber.obj.of.obj.curve.total)
    (he : MarkedMapTotalCurveNatural P P₁ F F₁ e) (hk : MarkedMapTotalCurveNatural P₁ P₂ F₁ F₂ k) :
    MarkedMapTotalCurveNatural P P₂ F F₂ (fun x => e x ≪≫ k x) := by
  refine (markedMapTotalCurveNatural_iff P P₂ F F₂ _).mpr fun x y a => ?_
  have h₁ := (markedMapTotalCurveNatural_iff P P₁ F F₁ e).mp he x y a
  have h₂ := (markedMapTotalCurveNatural_iff P₁ P₂ F₁ F₂ k).mp hk x y a
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]

/-- The equations of an identification of curves over and under a map of targets compose. -/
theorem chartCurve_comp {C C₁ C₂ V V₁ V₂ U U' W W₁ W₁' Z Z' : Scheme.{0}} {I : Type*}
    (e : C ⟶ C₁) (k : C₁ ⟶ C₂) (p : C ⟶ V) (p₁ : C₁ ⟶ V₁) (p₂ : C₂ ⟶ V₂)
    (h : V = V₁) (h₁ : V₁ = V₂) (o : I → (V ⟶ C)) (o₁ : I → (V₁ ⟶ C₁)) (o₂ : I → (V₂ ⟶ C₂))
    (f : C ⟶ Z) (f₁ : C₁ ⟶ Z') (f₂ : C₂ ⟶ W) (w : Z' ⟶ Z) (cover : U ⟶ Z) (cover' : U' ⟶ Z')
    (L : U' ⟶ U) (hw : cover' ≫ w = L ≫ cover)
    (a₁ : U ⟶ W₁) (a₂ : U ⟶ W) (a₁' : U' ⟶ W₁') (a₂' : U' ⟶ W) (l : W₁' ⟶ W₁)
    (ha₁ : L ≫ a₁ = a₁' ≫ l) (ha₂ : L ≫ a₂ = a₂') (j : C₂ ⟶ U') (b' : C₂ ⟶ W₁')
    (hj₁ : j ≫ a₁' = b') (hj₂ : j ≫ a₂' = f₂) (hj₃ : f₁ = k ≫ j ≫ cover')
    (he₁ : e ≫ p₁ = p ≫ eqToHom h) (he₂ : ∀ i, o i ≫ e = eqToHom h ≫ o₁ i) (he₃ : f = e ≫ f₁ ≫ w)
    (hk₁ : k ≫ p₂ = p₁ ≫ eqToHom h₁) (hk₂ : ∀ i, o₁ i ≫ k = eqToHom h₁ ≫ o₂ i) :
    (e ≫ k) ≫ p₂ = p ≫ eqToHom (h.trans h₁) ∧
      (∀ i, o i ≫ e ≫ k = eqToHom (h.trans h₁) ≫ o₂ i) ∧
      (j ≫ L) ≫ a₁ = b' ≫ l ∧ (j ≫ L) ≫ a₂ = f₂ ∧ f = (e ≫ k) ≫ (j ≫ L) ≫ cover := by
  subst h h₁ ha₂ hj₁ hj₃ he₃
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at he₁ he₂ hk₁ hk₂ ⊢
  refine ⟨by rw [Category.assoc, hk₁, he₁], fun i => by rw [← Category.assoc, he₂, hk₂], ?_, ?_, ?_⟩
  · rw [Category.assoc, ha₁, Category.assoc]
  · rw [Category.assoc, hj₂]
  · simp only [Category.assoc, hw]

/-- The chart of a family for one group gives a chart for a group to which its torsors are
extended, in terms of functors on the category of tests. -/
theorem principalChart_extend {𝒟 𝒥 : Type 1} [Category.{0} 𝒟] [Category.{0} 𝒥]
    (X : Over S) (n : ℕ) (P : (markedMapSlicePseudofunctor X.hom n).ObjectProperty)
    [P.IsClosedUnderMapObj] {B B' : Scheme.{0}} (Y : Over B) (Y' : Over B')
    (Q : (markedMapSlicePseudofunctor Y.hom n).ObjectProperty) [Q.IsClosedUnderMapObj]
    (Q' : (markedMapSlicePseudofunctor Y'.hom n).ObjectProperty) [Q'.IsClosedUnderMapObj]
    (G H : Grp (Over S)) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) P.fullsubcategory)
    (A' : CoherentGroupPresheafAction (yonedaGrp.obj H) P.fullsubcategory)
    (hF : ∀ V, IsGroupoid (P.fullsubcategory.obj ⟨op V⟩)) (z : 𝒟 ⥤ 𝒥)
    (R : 𝒥 ⥤ StackActionQuotientTotal G A) (R' : 𝒥 ⥤ StackActionQuotientTotal H A')
    (t : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
    (t' : (quotientSlice H.X (Over.mk (𝟙 S))).CoGrothendieck) (bd : 𝒟 → Scheme.{0})
    (u : ∀ x, bd x ⟶ t.fiber.E.left) (u' : ∀ x, bd x ⟶ t'.fiber.E.left)
    (l : t'.fiber.E ⟶ t.fiber.E) (hu : ∀ x, u x = u' x ≫ l.left)
    (cover : (t.fiber.E ⊗ X).left ⟶ Y.left) (cover' : (t'.fiber.E ⊗ X).left ⟶ Y'.left)
    (w : Y'.left ⟶ Y.left) (hw : cover' ≫ w = (l ▷ X).left ≫ cover)
    (a : ∀ x, (R.obj (z.obj x)).base.base.left ⟶ bd x) (ha : ∀ x, IsIso (a x))
    (a' : ∀ x, (R'.obj (z.obj x)).base.base.left ⟶ bd x) (ha' : ∀ x, IsIso (a' x))
    (m : ∀ x, ((torsorTotalSpace H).obj (R'.obj x).base).X ⟶ ((torsorTotalSpace G).obj (R.obj x).base).X)
    (hmχ : ∀ x, (m (z.obj x)).left ≫ (R.obj (z.obj x)).base.fiber.π.left ≫ a x =
      (R'.obj (z.obj x)).base.fiber.π.left ≫ a' x)
    (hmn : ∀ {x y : 𝒥} (f : x ⟶ y), ((torsorTotalSpace H).map (R'.map f).base).hom ≫ m y =
      m x ≫ ((torsorTotalSpace G).map (R.map f).base).hom)
    (hmv : ∀ x (V : Over S) (s : V ⟶ ((torsorTotalSpace H).obj (R'.obj x).base).X),
      Nonempty (coherentEquivariantMap_at H A' _ V s (R'.obj x).fiber ≅
        coherentEquivariantMap_at G A _ V (s ≫ m x) (R.obj x).fiber))
    (σ : ∀ x, (R.obj x).base ⟶ t) (σ' : ∀ x, (R'.obj x).base ⟶ t')
    (hσ : ∀ x, m x ≫ ((torsorTotalSpace G).map (σ x)).hom = ((torsorTotalSpace H).map (σ' x)).hom ≫ l)
    (GX : 𝒟 ⥤ P.fullsubcategory.CoGrothendieck) (GY : 𝒟 ⥤ Q.fullsubcategory.CoGrothendieck)
    (GY' : 𝒟 ⥤ Q'.fullsubcategory.CoGrothendieck)
    (hb : ∀ x, (GY.obj x).base.left = (GY'.obj x).base.left)
    (e : ∀ x, (GY.obj x).fiber.obj.of.obj.curve.total ≅ (GY'.obj x).fiber.obj.of.obj.curve.total)
    (hen : MarkedMapTotalCurveNatural Q Q' GY GY' e)
    (he : ∀ x,
      let ξ := (GY'.obj x).fiber.obj.of.obj
      let ζ := (GY.obj x).fiber.obj.of.obj
      (e x).hom ≫ ξ.curve.toBase = ζ.curve.toBase ≫ eqToHom (hb x) ∧
      (∀ i, ζ.curve.marking i ≫ (e x).hom = eqToHom (hb x) ≫ ξ.curve.marking i) ∧
      ζ.map ≫ Limits.pullback.fst Y.hom (GY.obj x).base.hom =
        (e x).hom ≫ ξ.map ≫ Limits.pullback.fst Y'.hom (GY'.obj x).base.hom ≫ w)
    (hx : ∀ x, (GX.obj x).base.left = bd x) :
    let chart := fun {B : Scheme.{0}} (Y : Over B)
        (Q : (markedMapSlicePseudofunctor Y.hom n).ObjectProperty) [Q.IsClosedUnderMapObj]
        (G : Grp (Over S)) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) P.fullsubcategory)
        (R₀ : 𝒥 ⥤ StackActionQuotientTotal G A)
        (t : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck) (u : ∀ x, bd x ⟶ t.fiber.E.left)
        (cover : (t.fiber.E ⊗ X).left ⟶ Y.left)
        (a : ∀ x, (R₀.obj (z.obj x)).base.base.left ⟶ bd x)
        (GY : 𝒟 ⥤ Q.fullsubcategory.CoGrothendieck) (ρ : ∀ x, (R₀.obj x).base ⟶ t) =>
      let H := quotientSlice G.X (Over.mk (𝟙 S))
      let E := torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
      let R := R₀ ⋙ Pseudofunctor.CoGrothendieck.forget _
      ∃ (s : (z ⋙ R) ⋙ Pseudofunctor.CoGrothendieck.forget H ⟶ (z ⋙ R) ⋙ E),
        s ≫ Functor.whiskerLeft (z ⋙ R) (torsorTotalProjection G) = 𝟙 _ ∧
        ∃ (hy : ∀ x, (GY.obj x).base.left = bd x)
          (k : ∀ x, (GY.obj x).fiber.obj.of.obj.curve.total ≅ (GX.obj x).fiber.obj.of.obj.curve.total),
          MarkedMapTotalCurveNatural Q P GY GX k ∧
          ∀ x,
            let w := R₀.obj (z.obj x)
            let y := coherentEquivariantMap_at G A ((torsorTotalSpace G).obj w.base) w.base.base
              (s.app x) w.fiber
            let ξ := (GX.obj x).fiber.obj.of.obj
            let ζ := (GY.obj x).fiber.obj.of.obj
            (s.app x ≫ E.map (ρ (z.obj x))).left = a x ≫ u x ∧
            (∃ e : (⟨w.base.base, y⟩ : P.fullsubcategory.CoGrothendieck) ≅ GX.obj x,
              e.hom.base.left = a x ≫ eqToHom (hx x).symm) ∧
            (k x).hom ≫ ξ.curve.toBase = ζ.curve.toBase ≫ eqToHom ((hy x).trans (hx x).symm) ∧
            (∀ i, ζ.curve.marking i ≫ (k x).hom = eqToHom ((hy x).trans (hx x).symm) ≫ ξ.curve.marking i) ∧
            ∃ j : ξ.curve.total ⟶ (t.fiber.E ⊗ X).left,
              j ≫ (SemiCartesianMonoidalCategory.fst t.fiber.E X).left =
                ξ.curve.toBase ≫ eqToHom (hx x) ≫ u x ∧
              j ≫ (SemiCartesianMonoidalCategory.snd t.fiber.E X).left =
                ξ.map ≫ Limits.pullback.fst X.hom (GX.obj x).base.hom ∧
              ζ.map ≫ Limits.pullback.fst Y.hom (GY.obj x).base.hom = (k x).hom ≫ j ≫ cover
    chart Y' Q' H A' R' t' u' cover' a' GY' σ' → chart Y Q G A R t u cover a GY σ := by
  intro chart
  rintro ⟨s, hs, hy, k, nk, h⟩
  obtain ⟨s', hs', hγ⟩ := exists_extendedSection G H
    (z ⋙ R' ⋙ Pseudofunctor.CoGrothendieck.forget _) (z ⋙ R ⋙ Pseudofunctor.CoGrothendieck.forget _)
    (fun x => a' x ≫ inv (a x)) (fun x => inferInstance) (fun x => m (z.obj x))
    (fun x => by
      apply (cancel_mono (a x)).mp
      refine (Category.assoc _ _ _).trans ((hmχ x).trans ?_)
      exact (congrArg ((R'.obj (z.obj x)).base.fiber.π.left ≫ ·)
        ((Category.assoc _ _ _).trans ((congrArg (a' x ≫ ·) (IsIso.inv_hom_id (a x))).trans
          (Category.comp_id _))).symm).trans (Category.assoc _ _ _).symm)
    (fun f => hmn (z.map f)) s hs
  refine ⟨s', hs', fun x => (hb x).trans (hy x), fun x => e x ≪≫ k x,
    markedMapTotalCurveNatural_comp Q Q' P GY GY' GX e k hen nk, fun x => ?_⟩
  obtain ⟨h₁, ⟨i, hi⟩, h₂, h₃, j, hj₁, hj₂, hj₃⟩ := h x
  obtain ⟨γ', hγi, hγl, hγs⟩ := hγ x
  obtain ⟨he₁, he₂, he₃⟩ := he x
  have hχ : a' x = γ'.left ≫ a x := by
    rw [hγl, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hγe : IsIso γ'.left := inferInstanceAs (IsIso ((Over.forget S).map γ'))
  have hf : (l ▷ X).left ≫ (SemiCartesianMonoidalCategory.fst t.fiber.E X).left =
      (SemiCartesianMonoidalCategory.fst t'.fiber.E X).left ≫ l.left :=
    congrArg Over.Hom.left (CartesianMonoidalCategory.whiskerRight_fst l X)
  have hsn : (l ▷ X).left ≫ (SemiCartesianMonoidalCategory.snd t.fiber.E X).left =
      (SemiCartesianMonoidalCategory.snd t'.fiber.E X).left :=
    congrArg Over.Hom.left (CartesianMonoidalCategory.whiskerRight_snd l X)
  obtain ⟨c₁, c₂, c₃, c₄, c₅⟩ := chartCurve_comp (e x).hom (k x).hom _ _ _ (hb x)
    ((hy x).trans (hx x).symm) _ _ _ _ _ _ w cover cover' (l ▷ X).left hw _ _ _ _ l.left hf hsn
    j _ hj₁ hj₂ hj₃ he₁ he₂
    (he₃.trans (congrArg ((e x).hom ≫ ·) (Category.assoc _ _ _).symm)) h₂ h₃
  refine ⟨?_, ?_, c₁, c₂, j ≫ (l ▷ X).left, c₃.trans ?_, c₄, c₅⟩
  · apply (cancel_epi γ'.left).mp
    rw [hu, ← Category.assoc (γ'.left), ← hχ, ← Category.assoc, ← h₁]
    have h := congrArg (· ≫ ((torsorTotalSpace G).map (σ (z.obj x))).hom) hγs
    simp only [Category.assoc] at h
    exact congrArg Over.Hom.left (h.trans ((congrArg (s.app x ≫ ·) (hσ (z.obj x))).trans
      (Category.assoc _ _ _).symm))
  · obtain ⟨j', hj'⟩ := exists_extendedValue G A hF (R.obj (z.obj x)).fiber γ'
      (s.app x ≫ m (z.obj x)) (s'.app x) hγs _ (hmv (z.obj x) _ (s.app x)) i
    refine ⟨j', ?_⟩
    apply (cancel_epi γ'.left).mp
    refine (congrArg Over.Hom.left hj').trans (hi.trans ?_)
    rw [hχ, Category.assoc]
  · rw [hu]
    simp only [Category.assoc]

end HodgeAtoms
