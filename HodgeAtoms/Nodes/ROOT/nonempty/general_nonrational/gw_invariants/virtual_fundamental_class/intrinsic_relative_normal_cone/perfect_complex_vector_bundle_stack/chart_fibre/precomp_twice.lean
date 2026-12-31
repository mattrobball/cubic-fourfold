module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.categorical_pullback_square
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.co_grothendieck_hom_is_iso_of_components

/-!
# Total category of a double precomposition as a categorical pullback

For functors `θ : C₀ ⥤ C₁`, `G : C₁ ⥤ C₂` and a category-valued pseudofunctor `A` on `C₂`, the
total category of `θ.op.toPseudofunctor.comp (G.op.toPseudofunctor.comp A)` is equivalent to the
categorical pullback of the total category of `A` and `θ ⋙ G`, compatibly with the second
projection and the forgetful functor to `C₀`.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Bicategory

namespace HodgeAtoms

open HodgeAtoms.Stack

/-- Double precomposition identifies the given fibre object with the pullback triple glued by the identity over its original base. -/
theorem exists_equivalence_categoricalPullback_precomp_twice_marked
    {C₀ C₁ C₂ : Type*} [Category* C₀] [Category* C₁] [Category* C₂]
    (θ : C₀ ⥤ C₁) (G : C₁ ⥤ C₂)
    (A : LocallyDiscrete C₂ᵒᵖ ⥤ᵖ Cat) :
    ∃ H : (θ.op.toPseudofunctor.comp (G.op.toPseudofunctor.comp A)).CoGrothendieck ⥤
        CategoricalPullback (Pseudofunctor.CoGrothendieck.forget A) (θ ⋙ G),
      H.IsEquivalence ∧
      ∃ p : H ⋙ CategoricalPullback.π₂ _ _ ≅ Pseudofunctor.CoGrothendieck.forget
          (θ.op.toPseudofunctor.comp (G.op.toPseudofunctor.comp A)),
        ∀ x, ∃ e : H.obj x ≅ ⟨⟨G.obj (θ.obj x.base), x.fiber⟩, x.base, Iso.refl _⟩,
          e.hom.snd = p.hom.app x := by
  let B₁ : LocallyDiscrete C₁ᵒᵖ ⥤ᵖ Cat := G.op.toPseudofunctor.comp A
  let B₂ : LocallyDiscrete C₀ᵒᵖ ⥤ᵖ Cat := θ.op.toPseudofunctor.comp B₁
  let l : B₂.CoGrothendieck ⥤ A.CoGrothendieck :=
    coGrothendieckPrecomp θ B₁ ⋙ coGrothendieckPrecomp G A
  let r : B₂.CoGrothendieck ⥤ C₀ := Pseudofunctor.CoGrothendieck.forget B₂
  let f : A.CoGrothendieck ⥤ C₂ := Pseudofunctor.CoGrothendieck.forget A
  let g : C₀ ⥤ C₂ := θ ⋙ G
  let ε : l ⋙ f ≅ r ⋙ g := Iso.refl (l ⋙ f)
  have hfull : ∀ (x y : B₂.CoGrothendieck)
      (m : l.obj x ⟶ l.obj y) (n : r.obj x ⟶ r.obj y),
      f.map m ≫ ε.hom.app y = ε.hom.app x ≫ g.map n →
        ∃! h : x ⟶ y, l.map h = m ∧ r.map h = n := by
    intro x y m n hm
    have hεy : ε.hom.app y = 𝟙 (f.obj (l.obj y)) := by
      simp only [ε, Iso.refl_hom, NatTrans.id_app]
      rfl
    have hεx : ε.hom.app x = 𝟙 (g.obj (r.obj x)) := by
      simp only [ε, Iso.refl_hom, NatTrans.id_app]
      rfl
    have hfg : f.map m = g.map n := by
      have h1 : f.map m ≫ ε.hom.app y = f.map m := by
        rw [hεy]
        exact Category.comp_id (f.map m)
      have h2 : ε.hom.app x ≫ g.map n = g.map n := by
        rw [hεx]
        exact Category.id_comp (g.map n)
      exact h1.symm.trans (hm.trans h2)
    have hmbase : m.base = G.map (θ.map n) := hfg
    rcases m with ⟨mb, mf⟩
    dsimp at hmbase
    subst hmbase
    refine ⟨Pseudofunctor.CoGrothendieck.Hom.mk n mf, ⟨?_, ?_⟩, ?_⟩
    · simp only [l, Functor.comp_map, coGrothendieckPrecomp_map]
      rfl
    · simp [r, Pseudofunctor.CoGrothendieck.forget_map]
    · rintro h' ⟨h'l, h'r⟩
      rcases h' with ⟨h'b, h'f⟩
      have hb : h'b = n := by
        have h := h'r
        simp only [r, Pseudofunctor.CoGrothendieck.forget_map] at h
        exact h
      subst h'b
      have hf : h'f = mf := by
        have h'l' := h'l
        simp only [l, Functor.comp_map, coGrothendieckPrecomp_map] at h'l'
        injection h'l' with _ hf
      subst hf
      rfl
  have hess : ∀ (a : A.CoGrothendieck) (d : C₀)
      (ζ : f.obj a ≅ g.obj d),
      ∃ (x : B₂.CoGrothendieck) (i : l.obj x ≅ a) (k : r.obj x ≅ d),
        f.map i.hom ≫ ζ.hom = ε.hom.app x ≫ g.map k.hom := by
    intro a d ζ
    let x : B₂.CoGrothendieck :=
      ⟨d, (A.map ζ.inv.op.toLoc).toFunctor.obj a.fiber⟩
    let ah : l.obj x ⟶ a :=
      Pseudofunctor.CoGrothendieck.Hom.mk ζ.inv (𝟙 _)
    have hbaseIso : IsIso ah.base := by
      change IsIso ζ.inv
      infer_instance
    have hfiberIso : IsIso ah.fiber := by
      change IsIso (𝟙 (l.obj x).fiber)
      infer_instance
    have hahIso : IsIso ah :=
      @coGrothendieck_hom_isIso_of_components _ _ A _ _ ah hbaseIso hfiberIso
    let i : l.obj x ≅ a := asIso ah
    let k : r.obj x ≅ d := Iso.refl d
    have h1 : f.map i.hom = ζ.inv := by
      simp only [f, i, ah, asIso_hom, Pseudofunctor.CoGrothendieck.forget_map]
      rfl
    have h2 : ε.hom.app x = 𝟙 (g.obj d) := by
      simp only [ε, Iso.refl_hom, NatTrans.id_app]
      rfl
    have h3 : g.map k.hom = 𝟙 (g.obj d) := by
      simp only [k, Iso.refl_hom]
      exact g.map_id d
    refine ⟨x, i, k, ?_⟩
    rw [h1, h2, h3]
    exact (Iso.inv_hom_id ζ).trans (Category.id_comp _).symm
  exact exists_equivalence_categoricalPullback_marked l r ε hfull hess

/-- The total category of a double precomposition is the categorical pullback of the total
category of the inner pseudofunctor along the composite base functor. -/
theorem exists_equivalence_categoricalPullback_precomp_twice
    {C₀ C₁ C₂ : Type*} [Category* C₀] [Category* C₁] [Category* C₂]
    (θ : C₀ ⥤ C₁) (G : C₁ ⥤ C₂)
    (A : LocallyDiscrete C₂ᵒᵖ ⥤ᵖ Cat) :
    ∃ H : (θ.op.toPseudofunctor.comp (G.op.toPseudofunctor.comp A)).CoGrothendieck ⥤
        CategoricalPullback (Pseudofunctor.CoGrothendieck.forget A) (θ ⋙ G),
      H.IsEquivalence ∧
      Nonempty (H ⋙ CategoricalPullback.π₂ _ _
        ≅ Pseudofunctor.CoGrothendieck.forget
            (θ.op.toPseudofunctor.comp (G.op.toPseudofunctor.comp A))) := by
  obtain ⟨H, hH, p, _⟩ := exists_equivalence_categoricalPullback_precomp_twice_marked θ G A
  exact ⟨H, hH, ⟨p⟩⟩

end HodgeAtoms
