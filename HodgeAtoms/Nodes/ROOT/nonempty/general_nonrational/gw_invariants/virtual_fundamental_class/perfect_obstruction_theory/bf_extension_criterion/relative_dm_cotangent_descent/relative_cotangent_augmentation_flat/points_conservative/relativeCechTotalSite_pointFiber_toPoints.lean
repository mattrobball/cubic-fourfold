module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.Sites.Point.Map
public import Mathlib.CategoryTheory.Sites.Point.OfIsCofiltered
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.topology

public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A natural map from the fibers of a point on the scheme étale site to the chart point sets
descends to the point obtained by mapping that point to the total site. -/
@[blueprint "relativeCechTotalSite_pointFiber_toPoints"]
theorem relativeCechTotalSite_pointFiber_toPoints
    (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}) (T : AlgebraicGeometry.Scheme.{u})
    (q : GrothendieckTopology.Point.{u + 1}
      (AlgebraicGeometry.Scheme.smallEtaleTopology T))
    (F : T.Etale ⥤ SimplicialSpaceEtaleSite D)
    [F.IsCocontinuous (AlgebraicGeometry.Scheme.smallEtaleTopology T)
      (SimplicialSpaceEtaleSite.topology D)]
    [LocallySmall.{u + 1} (SimplicialSpaceEtaleSite D)]
    (β : ∀ Z : T.Etale, q.fiber.obj Z →
      Points ((SimplicialSpaceEtaleSite.source).obj (F.obj Z)).obj)
    (hβ : ∀ {Z Z' : T.Etale} (g : Z ⟶ Z') (x : q.fiber.obj Z),
      Points.map ((SimplicialSpaceEtaleSite.source).map (F.map g)).hom (β Z x) =
        β Z' ((q.fiber).map g x)) :
    let K := SimplicialSpaceEtaleSite.topology D
    ∃ α : ∀ V : SimplicialSpaceEtaleSite D,
      (q.map F K).fiber.obj V →
        Points ((SimplicialSpaceEtaleSite.source).obj V).obj,
      (∀ {V W : SimplicialSpaceEtaleSite D} (g : V ⟶ W) (z : (q.map F K).fiber.obj V),
        Points.map ((SimplicialSpaceEtaleSite.source).map g).hom (α V z) =
          α W ((q.map F K).fiber.map g z)) ∧
      (∀ (e : q.fiber.Elements) (V : SimplicialSpaceEtaleSite D)
        (g : F.obj e.obj ⟶ V),
        α V (CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered.fiberMk
          (p := Functor.Elements.π q.fiber ⋙ F) g) =
          Points.map ((SimplicialSpaceEtaleSite.source).map g).hom
            (β e.obj e.val)) := by
  classical
  intro K
  let p : q.fiber.Elements ⥤ SimplicialSpaceEtaleSite D := Functor.Elements.π q.fiber ⋙ F
  have hmap : (q.map F K).fiber =
      GrothendieckTopology.Point.ofIsCofiltered.fiber p := rfl
  have rep : ∀ (V : SimplicialSpaceEtaleSite D)
      (z : (q.map F K).fiber.obj V),
      ∃ (e : q.fiber.Elements) (g : F.obj e.obj ⟶ V),
        GrothendieckTopology.Point.ofIsCofiltered.fiberMk (p := p) g = z := by
    intro V z
    obtain ⟨U, f, hf⟩ :=
      GrothendieckTopology.Point.ofIsCofiltered.fiberMk_jointly_surjective (p := p) z
    exact ⟨U, f, hf⟩
  choose e g hg using rep
  have welldef : ∀ (V : SimplicialSpaceEtaleSite D)
      (e₁ : q.fiber.Elements) (g₁ : F.obj e₁.obj ⟶ V)
      (e₂ : q.fiber.Elements) (g₂ : F.obj e₂.obj ⟶ V),
      GrothendieckTopology.Point.ofIsCofiltered.fiberMk (p := p) g₁ =
        GrothendieckTopology.Point.ofIsCofiltered.fiberMk (p := p) g₂ →
      Points.map ((SimplicialSpaceEtaleSite.source).map g₁).hom (β e₁.obj e₁.val) =
        Points.map ((SimplicialSpaceEtaleSite.source).map g₂).hom (β e₂.obj e₂.val) := by
    intro V e₁ g₁ e₂ g₂ h
    classical
    let m := IsCofiltered.min e₁ e₂
    let hL := IsCofiltered.minToLeft e₁ e₂
    let hR := IsCofiltered.minToRight e₁ e₂
    have hL₁ : GrothendieckTopology.Point.ofIsCofiltered.fiberMk (p := p)
        (p.map hL ≫ g₁) =
        GrothendieckTopology.Point.ofIsCofiltered.fiberMk (p := p) g₁ :=
      GrothendieckTopology.Point.ofIsCofiltered.fiberMk_map_comp (p := p) hL g₁
    have hR₁ : GrothendieckTopology.Point.ofIsCofiltered.fiberMk (p := p)
        (p.map hR ≫ g₂) =
        GrothendieckTopology.Point.ofIsCofiltered.fiberMk (p := p) g₂ :=
      GrothendieckTopology.Point.ofIsCofiltered.fiberMk_map_comp (p := p) hR g₂
    have h' : GrothendieckTopology.Point.ofIsCofiltered.fiberMk (p := p)
        (p.map hL ≫ g₁) =
        GrothendieckTopology.Point.ofIsCofiltered.fiberMk (p := p)
          (p.map hR ≫ g₂) :=
      hL₁.trans (h.trans hR₁.symm)
    obtain ⟨W, cw, hW⟩ :=
      GrothendieckTopology.Point.ofIsCofiltered.exists_of_fiberMk_eq_fiberMk
        (p := p) h'
    have hi : p.map (cw ≫ hL) ≫ g₁ = p.map (cw ≫ hR) ≫ g₂ := by
      have hcc : p.map cw ≫ (p.map hL ≫ g₁) =
          p.map cw ≫ (p.map hR ≫ g₂) := hW
      simpa only [Functor.map_comp, Category.assoc] using hcc
    have hF : F.map (cw ≫ hL).hom ≫ g₁ = F.map (cw ≫ hR).hom ≫ g₂ := hi
    have hm₁ : (q.fiber).map (cw ≫ hL).hom W.val = e₁.val := (cw ≫ hL).map_val
    have hm₂ : (q.fiber).map (cw ≫ hR).hom W.val = e₂.val := (cw ≫ hR).map_val
    have hB₁ := hβ (cw ≫ hL).hom W.val
    rw [hm₁] at hB₁
    have hB₂ := hβ (cw ≫ hR).hom W.val
    rw [hm₂] at hB₂
    have c₁ : ((SimplicialSpaceEtaleSite.source).map
        (F.map (cw ≫ hL).hom ≫ g₁)).hom =
        ((SimplicialSpaceEtaleSite.source).map
          (F.map (cw ≫ hL).hom)).hom ≫
          ((SimplicialSpaceEtaleSite.source).map g₁).hom := by
      simp
    have c₂ : ((SimplicialSpaceEtaleSite.source).map
        (F.map (cw ≫ hR).hom ≫ g₂)).hom =
        ((SimplicialSpaceEtaleSite.source).map
          (F.map (cw ≫ hR).hom)).hom ≫
          ((SimplicialSpaceEtaleSite.source).map g₂).hom := by
      simp
    have hs : ((SimplicialSpaceEtaleSite.source).map
        (F.map (cw ≫ hL).hom ≫ g₁)).hom =
        ((SimplicialSpaceEtaleSite.source).map
          (F.map (cw ≫ hR).hom ≫ g₂)).hom := by
      rw [hF]
    calc
      Points.map ((SimplicialSpaceEtaleSite.source).map g₁).hom (β e₁.obj e₁.val)
          = Points.map ((SimplicialSpaceEtaleSite.source).map g₁).hom
              (Points.map ((SimplicialSpaceEtaleSite.source).map
                (F.map (cw ≫ hL).hom)).hom (β W.obj W.val)) := by
            rw [hB₁]
      _ = Points.map
          (((SimplicialSpaceEtaleSite.source).map
            (F.map (cw ≫ hL).hom)).hom ≫
            ((SimplicialSpaceEtaleSite.source).map g₁).hom) (β W.obj W.val) :=
            (pointsMap_comp _ _ _).symm
      _ = Points.map ((SimplicialSpaceEtaleSite.source).map
            (F.map (cw ≫ hL).hom ≫ g₁)).hom (β W.obj W.val) := by
            rw [c₁]
      _ = Points.map ((SimplicialSpaceEtaleSite.source).map
            (F.map (cw ≫ hR).hom ≫ g₂)).hom (β W.obj W.val) := by
            rw [hs]
      _ = Points.map
          (((SimplicialSpaceEtaleSite.source).map
            (F.map (cw ≫ hR).hom)).hom ≫
            ((SimplicialSpaceEtaleSite.source).map g₂).hom) (β W.obj W.val) := by
            rw [c₂]
      _ = Points.map ((SimplicialSpaceEtaleSite.source).map g₂).hom
            (Points.map ((SimplicialSpaceEtaleSite.source).map
              (F.map (cw ≫ hR).hom)).hom (β W.obj W.val)) :=
            pointsMap_comp _ _ _
      _ = Points.map ((SimplicialSpaceEtaleSite.source).map g₂).hom (β e₂.obj e₂.val) := by
            rw [hB₂]
  let α : ∀ V : SimplicialSpaceEtaleSite D,
      (q.map F K).fiber.obj V →
        Points ((SimplicialSpaceEtaleSite.source).obj V).obj :=
    fun V z => Points.map ((SimplicialSpaceEtaleSite.source).map (g V z)).hom
      (β (e V z).obj (e V z).val)
  have hαrep : ∀ (e₀ : q.fiber.Elements) (V : SimplicialSpaceEtaleSite D)
      (g₀ : F.obj e₀.obj ⟶ V),
      α V (GrothendieckTopology.Point.ofIsCofiltered.fiberMk (p := p) g₀) =
        Points.map ((SimplicialSpaceEtaleSite.source).map g₀).hom
          (β e₀.obj e₀.val) := by
    intro e₀ V g₀
    exact welldef V (e V _) (g V _) e₀ g₀ (hg V _)
  have hαnat : ∀ {V W : SimplicialSpaceEtaleSite D} (g₀ : V ⟶ W)
      (z : (q.map F K).fiber.obj V),
      Points.map ((SimplicialSpaceEtaleSite.source).map g₀).hom (α V z) =
        α W ((q.map F K).fiber.map g₀ z) := by
    intro V W g₀ z
    have hmapz : (q.map F K).fiber.map g₀ z =
        GrothendieckTopology.Point.ofIsCofiltered.fiberMk (p := p)
          (g V z ≫ g₀) := by
      have h1 := GrothendieckTopology.Point.ofIsCofiltered.fiber_map_fiberMk
        (p := p) (g V z) g₀
      rw [hg V z] at h1
      exact h1
    have c : ((SimplicialSpaceEtaleSite.source).map (g V z ≫ g₀)).hom =
        ((SimplicialSpaceEtaleSite.source).map (g V z)).hom ≫
          ((SimplicialSpaceEtaleSite.source).map g₀).hom := by
      simp
    calc
      Points.map ((SimplicialSpaceEtaleSite.source).map g₀).hom (α V z)
          = Points.map ((SimplicialSpaceEtaleSite.source).map g₀).hom
              (Points.map ((SimplicialSpaceEtaleSite.source).map (g V z)).hom
                (β (e V z).obj (e V z).val)) := by
            rfl
      _ = Points.map
          (((SimplicialSpaceEtaleSite.source).map (g V z)).hom ≫
            ((SimplicialSpaceEtaleSite.source).map g₀).hom)
            (β (e V z).obj (e V z).val) :=
            (pointsMap_comp _ _ _).symm
      _ = Points.map
          ((SimplicialSpaceEtaleSite.source).map (g V z ≫ g₀)).hom
            (β (e V z).obj (e V z).val) := by
            rw [c]
      _ = α W ((q.map F K).fiber.map g₀ z) := by
            rw [hmapz, hαrep]
  exact ⟨α, hαnat, hαrep⟩

end HodgeAtoms.Stack
