module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwines

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.action_domain_map

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack Limits TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max


open Pseudofunctor.CoGrothendieck (map mapCompIso)
open HodgeAtoms.Cones
set_option quotPrecheck false

local notation "fibre(" Z ", " T ")" => (Z).toSchPseudofunctor.obj ⟨op T⟩
local notation "atTest(" φ ", " T ")" => ((φ).app ⟨op T⟩).toFunctor
local notation "pullScalar(" A ", " q ", " p ", " f ", " c ", " x ")" =>
  scalarActionPullbackAt q p (A).action f c ((A).restrictSection f c) x

theorem nativeLift_domainComponent {C D E F : Type*}
    [Category* C] [Category* D] [Category* E] [Category* F]
    {q : C ⥤ D} {b : D ⥤ F} {v : C ⥤ E} {pr : E ⥤ F}
    (a : q ⋙ b ≅ v ⋙ pr) {x y : C} (k : x ≅ y)
    (hk : HEq (q.map k.hom) (𝟙 (q.obj y))) (h : q.obj x = q.obj y)
    {w : E} (e : w ≅ v.obj x)
    {z : F} (p : pr.obj w ⟶ z) (t : z ⟶ b.obj (q.obj x))
    (he : pr.map e.hom = p ≫ t ≫ a.hom.app x) :
    pr.map (e ≪≫ v.mapIso k).hom =
      p ≫ t ≫ b.map (eqToHom h) ≫ a.hom.app y := by
  have hh : q.map k.hom = eqToHom h := by
    apply eq_of_heq
    have hl : ∀ {i j : D} (h : i = j), HEq (𝟙 j) (eqToHom h) := by
      rintro i j rfl
      rfl
    exact hk.trans (hl h)
  rw [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, CategoryTheory.Functor.map_comp, he]
  have ha := a.hom.naturality k.hom
  simp only [CategoryTheory.Functor.comp_map, hh] at ha
  rw [Category.assoc, Category.assoc, ← ha]

set_option cleanup.letToHave false in
theorem nativeLift_pastingComponent {C : Type 1} [Category.{0} C]
    {D N W V : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0,1}}
    {D₀ N₀ W₀ V₀ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{1,2}}
    (A : D ⟶ N) (φ : N ⟶ V) (g : D ⟶ W) (B : W ⟶ V)
    (A₀ : D₀ ⟶ N₀) (f₀ : N₀ ⟶ V₀) (g₀ : D₀ ⟶ W₀) (B₀ : W₀ ⟶ V₀)
    (u : D.CoGrothendieck ⥤ D₀.CoGrothendieck)
    (a : N.CoGrothendieck ⥤ N₀.CoGrothendieck)
    (v : W.CoGrothendieck ⥤ W₀.CoGrothendieck)
    (b : V.CoGrothendieck ⥤ V₀.CoGrothendieck)
    (ca : map A ⋙ a ≅ u ⋙ map A₀)
    (cb : map B ⋙ b ≅ v ⋙ map B₀)
    (τ : map φ ⋙ b ≅ a ⋙ map f₀)
    (δ : u ⋙ map g₀ ≅ map g ⋙ v)
    (η : map (A₀ ≫ f₀) ≅ map (g₀ ≫ B₀)) :
  let f := map f₀
  let β := (mapCompIso A₀ f₀).symm ≪≫ η ≪≫ mapCompIso g₀ B₀
  ∀ θ : map (A ≫ φ) ⋙ b ≅ map (g ≫ B) ⋙ b,
  θ = (
    Functor.isoWhiskerRight (mapCompIso A φ) b ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (map A) τ ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ca f ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft u β ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight δ (map B₀) ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (map g) cb.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (mapCompIso g B).symm b) →
  ∀ γ : A ≫ φ ≅ g ≫ B,
    (∀ x, b.map (totalModificationComponent γ x).hom = θ.hom.app x) →
  ∀ (x : D.CoGrothendieck) (y : W.CoGrothendieck) (k : (map g).obj x ≅ y)
    (m : (map (A ≫ φ)).obj x ⟶ (map B).obj y),
    m = (totalModificationComponent γ x).hom ≫ (map B).map k.hom →
    b.map m ≫ cb.hom.app y =
      τ.hom.app ((map A).obj x) ≫ f.map (ca.hom.app x) ≫ η.hom.app (u.obj x) ≫
        (map B₀).map (δ.app x ≪≫ v.mapIso k).hom := by
  intro f β θ hθ γ hγ x y k m hm
  subst m
  erw [CategoryTheory.Functor.map_comp, hγ, Category.assoc]
  have hc := cb.hom.naturality k.hom
  simp only [CategoryTheory.Functor.comp_map] at hc
  erw [hc, hθ]
  simp [f, β, mapCompIso]
  erw [eqToHom_refl, eqToHom_refl, eqToHom_refl, eqToHom_refl]
  erw [b.map_id, b.map_id, Category.id_comp, Category.id_comp, Category.id_comp, Category.comp_id]
  erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_app_assoc]
  rfl

end HodgeAtoms.Stack
