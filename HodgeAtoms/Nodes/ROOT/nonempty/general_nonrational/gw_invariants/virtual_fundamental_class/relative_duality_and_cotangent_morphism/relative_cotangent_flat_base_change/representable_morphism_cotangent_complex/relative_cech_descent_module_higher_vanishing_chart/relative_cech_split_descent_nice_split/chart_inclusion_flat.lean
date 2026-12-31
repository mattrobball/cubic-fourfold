module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_higher_vanishing_chart.relative_cech_split_descent_nice_split.chart_functors
public import Mathlib.CategoryTheory.Functor.Flat
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.iso_isEtaleSpaceHom
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_of_comp

public section

open CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u v w

/-- Two maps to an étale algebraic space over a base which agree on the base are equalized by an
étale map, universally. -/
theorem exists_etale_equalizer {A B Z : AlgSpace.{u}} (b : B ⟶ Z) (hb : IsEtaleSpaceHom b)
    (f g : A ⟶ B) (h : f ≫ b = g ≫ b) :
    ∃ (E : AlgSpace.{u}) (e : E ⟶ A), IsEtaleSpaceHom e ∧ e ≫ f = e ≫ g ∧
      ∀ ⦃Y : AlgSpace.{u}⦄ (y : Y ⟶ A), y ≫ f = y ≫ g → ∃ y' : Y ⟶ E, y' ≫ e = y := by
  obtain ⟨Q, p, q, hQ, -⟩ := exists_isPullback_algSpace b b
  let δ : B ⟶ Q := hQ.lift (𝟙 B) (𝟙 B) rfl
  have h₁ : δ ≫ p = 𝟙 B := hQ.lift_fst _ _ _
  have h₂ : δ ≫ q = 𝟙 B := hQ.lift_snd _ _ _
  have hδ : IsEtaleSpaceHom δ := isEtaleSpaceHom_of_comp δ p
    (isEtaleSpaceHom_of_isPullback_algSpace hQ hb)
    (by rw [h₁]; exact iso_isEtaleSpaceHom (Iso.refl B))
  let c : A ⟶ Q := hQ.lift f g h
  have hc₁ : c ≫ p = f := hQ.lift_fst _ _ _
  have hc₂ : c ≫ q = g := hQ.lift_snd _ _ _
  obtain ⟨E, e, r, hE, -⟩ := exists_isPullback_algSpace c δ
  refine ⟨E, e, isEtaleSpaceHom_of_isPullback_algSpace hE hδ, ?_, fun Y y hy => ?_⟩
  · rw [← hc₁, ← hc₂, ← Category.assoc, ← Category.assoc, hE.w, Category.assoc, Category.assoc,
      h₁, h₂]
  · refine ⟨hE.lift y (y ≫ f) (hQ.hom_ext ?_ ?_), hE.lift_fst _ _ _⟩
    · rw [Category.assoc, Category.assoc, hc₁, h₁, Category.comp_id]
    · rw [Category.assoc, Category.assoc, hc₂, h₂, Category.comp_id, hy]

variable {C : Type v} [Category.{w} C] {X : Cᵒᵖ ⥤ AlgSpace.{u}}

/-- An étale chart at the index of a space over the diagram, with a map from that space. -/
def underChart (Y : SimplicialSpaceEtaleSite X ⊤) {E : AlgSpace.{u}}
    (e : E ⟶ X.obj Y.obj.right) (he : IsEtaleSpaceHom e) (y : Y.obj.left ⟶ E)
    (hy : y ≫ e = Y.obj.hom) :
    StructuredArrow Y (chartInclusion X @IsEtaleSpaceHom) :=
  StructuredArrow.mk (Y := (⟨⟨E, Y.obj.right, e⟩, he⟩ : SimplicialSpaceEtaleSite X @IsEtaleSpaceHom))
    (ObjectProperty.homMk
      { left := y
        right := 𝟙 _
        w := by
          change y ≫ e = Y.obj.hom ≫ X.map (𝟙 _)
          rw [X.map_id, Category.comp_id, hy] })

/-- A map from an étale chart at the index of `Y` to an étale chart under `Y`. -/
def underChartHom (Y : SimplicialSpaceEtaleSite X ⊤) {E : AlgSpace.{u}}
    (e : E ⟶ X.obj Y.obj.right) (he : IsEtaleSpaceHom e) (y : Y.obj.left ⟶ E)
    (hy : y ≫ e = Y.obj.hom) (A : StructuredArrow Y (chartInclusion X @IsEtaleSpaceHom))
    (k : E ⟶ A.right.obj.left) (hk : k ≫ A.right.obj.hom = e ≫ X.map A.hom.hom.right)
    (hyk : y ≫ k = A.hom.hom.left) : underChart Y e he y hy ⟶ A :=
  StructuredArrow.homMk (ObjectProperty.homMk { left := k, right := A.hom.hom.right, w := hk })
    (by
      apply InducedCategory.hom_ext
      apply CommaMorphism.ext
      · exact hyk
      · exact Category.id_comp _)

theorem exists_underChart (Y : SimplicialSpaceEtaleSite X ⊤)
    (A : StructuredArrow Y (chartInclusion X @IsEtaleSpaceHom)) :
    ∃ (E : AlgSpace.{u}) (e : E ⟶ X.obj Y.obj.right) (_ : IsEtaleSpaceHom e)
      (y : Y.obj.left ⟶ E) (k : E ⟶ A.right.obj.left), y ≫ e = Y.obj.hom ∧
        k ≫ A.right.obj.hom = e ≫ X.map A.hom.hom.right ∧ y ≫ k = A.hom.hom.left := by
  obtain ⟨E, e, k, hE, -⟩ := exists_isPullback_algSpace (X.map A.hom.hom.right) A.right.obj.hom
  have hw : Y.obj.hom ≫ X.map A.hom.hom.right = A.hom.hom.left ≫ A.right.obj.hom :=
    A.hom.hom.w.symm
  exact ⟨E, e, isEtaleSpaceHom_of_isPullback_algSpace hE A.right.property,
    hE.lift _ _ hw, k, hE.lift_fst _ _ _, hE.w.symm, hE.lift_snd _ _ _⟩

/-- The étale charts of a diagram of algebraic spaces are flat among all spaces over the
diagram. -/
theorem representablyFlat_chartInclusion (X : Cᵒᵖ ⥤ AlgSpace.{u}) :
    RepresentablyFlat (chartInclusion X @IsEtaleSpaceHom) where
  cofiltered Y :=
    { nonempty := ⟨underChart Y (𝟙 _) (iso_isEtaleSpaceHom (Iso.refl _)) Y.obj.hom
        (Category.comp_id _)⟩
      cone_objs := fun A₁ A₂ => by
        obtain ⟨E₁, e₁, he₁, y₁, k₁, hy₁, hk₁, hyk₁⟩ := exists_underChart Y A₁
        obtain ⟨E₂, e₂, he₂, y₂, k₂, hy₂, hk₂, hyk₂⟩ := exists_underChart Y A₂
        obtain ⟨E, p, q, hE, -⟩ := exists_isPullback_algSpace e₁ e₂
        have hw : y₁ ≫ e₁ = y₂ ≫ e₂ := hy₁.trans hy₂.symm
        refine ⟨underChart Y (p ≫ e₁)
          (isEtaleSpaceHom_comp _ _ (isEtaleSpaceHom_of_isPullback_algSpace hE he₂) he₁)
          (hE.lift y₁ y₂ hw) (by rw [hE.lift_fst_assoc, hy₁]),
          underChartHom Y _ _ _ _ A₁ (p ≫ k₁) (by rw [Category.assoc, Category.assoc, hk₁])
            (by rw [hE.lift_fst_assoc, hyk₁]),
          underChartHom Y _ _ _ _ A₂ (q ≫ k₂)
            (by rw [Category.assoc, hk₂, hE.w, Category.assoc])
            (by rw [hE.lift_snd_assoc, hyk₂]), trivial⟩
      cone_maps := fun A₁ A₂ f g => by
        obtain ⟨E₁, e₁, he₁, y₁, k₁, hy₁, hk₁, hyk₁⟩ := exists_underChart Y A₁
        have hf : A₁.hom.hom.left ≫ f.right.hom.left = A₂.hom.hom.left :=
          congrArg (fun m => m.hom.left) (StructuredArrow.w f)
        have hg : A₁.hom.hom.left ≫ g.right.hom.left = A₂.hom.hom.left :=
          congrArg (fun m => m.hom.left) (StructuredArrow.w g)
        have hf' : A₁.hom.hom.right ≫ f.right.hom.right = A₂.hom.hom.right :=
          congrArg (fun m => m.hom.right) (StructuredArrow.w f)
        have hg' : A₁.hom.hom.right ≫ g.right.hom.right = A₂.hom.hom.right :=
          congrArg (fun m => m.hom.right) (StructuredArrow.w g)
        have hfw : f.right.hom.left ≫ A₂.right.obj.hom =
          A₁.right.obj.hom ≫ X.map f.right.hom.right := f.right.hom.w
        have hgw : g.right.hom.left ≫ A₂.right.obj.hom =
          A₁.right.obj.hom ≫ X.map g.right.hom.right := g.right.hom.w
        obtain ⟨E, e, he, hefg, hu⟩ := exists_etale_equalizer A₂.right.obj.hom A₂.right.property
          (k₁ ≫ f.right.hom.left) (k₁ ≫ g.right.hom.left) (by
            rw [Category.assoc, Category.assoc, hfw, hgw, ← Category.assoc, ← Category.assoc, hk₁,
              Category.assoc, Category.assoc, ← X.map_comp, ← X.map_comp, hf', hg'])
        obtain ⟨y, hy⟩ := hu y₁ (by
          rw [← Category.assoc, ← Category.assoc, hyk₁, hf, hg])
        refine ⟨underChart Y (e ≫ e₁) (isEtaleSpaceHom_comp _ _ he he₁) y
            (by rw [← Category.assoc, hy, hy₁]),
          underChartHom Y _ _ _ _ A₁ (e ≫ k₁) (by rw [Category.assoc, Category.assoc, hk₁])
            (by rw [← Category.assoc, hy, hyk₁]), ?_⟩
        apply StructuredArrow.hom_ext
        apply InducedCategory.hom_ext
        apply CommaMorphism.ext
        · change (e ≫ k₁) ≫ f.right.hom.left = (e ≫ k₁) ≫ g.right.hom.left
          rw [Category.assoc, Category.assoc, hefg]
        · exact hf'.trans hg'.symm }

end HodgeAtoms.Stack
