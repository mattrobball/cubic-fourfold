module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows

import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.test_cone

public section
open CategoryTheory Opposite AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map)
namespace HodgeAtoms.Stack
universe u

set_option backward.isDefEq.respectTransparency false in
/-- Projection of a marked arrow followed by the image of a test
and a fixed map out of the value of the section. -/
theorem markedSectionProjection {S : Scheme.{u}}
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (L : Over S ⥤ F.CoGrothendieck)
    (d : L ⋙ Pseudofunctor.CoGrothendieck.forget F ≅ 𝟭 _)
    (hd : ∀ V, ∃ h, (d.hom.app V).left = eqToHom h)
    (U B : Over S) (p : U ⟶ B) (y : F.obj ⟨op B⟩)
    (ε : L.obj U ⟶ (⟨B, y⟩ : F.CoGrothendieck))
    (hε : ε.base = d.hom.app U ≫ p)
    {V : Over S} {z : F.CoGrothendieck} (i : z ⟶ L.obj V)
    (hi : ∃ h, (totalProj F).map i = eqToHom h)
    (g : V ⟶ U) {T : Scheme.{u}} (f : T ⟶ U.left)
    (hg : ∃ h, g.left = eqToHom h ≫ f) (r : z.base.left = T) :
    ((i ≫ L.map g) ≫ ε).base.left = eqToHom r ≫ f ≫ p.left := by
  have hn : (L.map g).base ≫ d.hom.app U = d.hom.app V ≫ g := d.hom.naturality g
  have hh : ((i ≫ L.map g) ≫ ε).base = i.base ≫ d.hom.app V ≫ g ≫ p := by
    change (i.base ≫ (L.map g).base) ≫ ε.base = _
    rw [hε, Category.assoc, ← Category.assoc (L.map g).base, hn, Category.assoc]
  obtain ⟨h, h₁⟩ := hi
  obtain ⟨h', h₂⟩ := hd V
  obtain ⟨q, hq⟩ := hg
  rw [hh]
  change (totalProj F).map i ≫ (d.hom.app V).left ≫ g.left ≫ p.left = _
  rw [h₁, h₂, hq, Category.assoc, eqToHom_trans_assoc, eqToHom_trans_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Restricting a naturally marked section to a scheme over the base
gives a cone to the value there. The legs are the images of the test
maps under the marking and have the prescribed projection. -/
theorem neutralClassifyingCone {S : Scheme.{u}}
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (L : Over S ⥤ F.CoGrothendieck)
    (d : L ⋙ Pseudofunctor.CoGrothendieck.forget F ≅ 𝟭 _)
    (hd : ∀ V, ∃ h, (d.hom.app V).left = eqToHom h)
    (t : (schemeStack S).toSchPseudofunctor ⟶ sliceExtension F)
    (e : map t ⋙ sliceExtensionTotalComparison F ≅ schemeStackTotalFunctor S ⋙ L)
    (he : ∀ x, ∃ h, (totalProj F).map (e.hom.app x) = eqToHom h)
    (U B : Over S) (p : U ⟶ B) (y : F.obj ⟨op B⟩)
    (ε : L.obj U ⟶ (⟨B, y⟩ : F.CoGrothendieck))
    (hε : ε.base = d.hom.app U ≫ p) :
    let D := (schemeStack U.left).toSchPseudofunctor
    let s : D ⟶ (schemeStack S).toSchPseudofunctor := schemeStackMap U.hom
    ∃ a : map (s ≫ t) ⋙ sliceExtensionTotalComparison F ⟶ (Functor.const _).obj (L.obj U),
      (∀ x, ∃ g : (schemeStackTotalFunctor S).obj ((map s).obj x) ⟶ U,
        a.app x = e.hom.app ((map s).obj x) ≫ L.map g ∧
        ∃ h, g.left = eqToHom h ≫ x.fiber.down.as) ∧
      ∀ x, (a.app x ≫ ε).base.left =
        eqToHom ((map (s ≫ t)).obj x).fiber.2 ≫ x.fiber.down.as ≫ p.left := by
  intro D s
  let K := map s ⋙ schemeStackTotalFunctor S
  obtain ⟨g, hg, hnat⟩ := schemeStackTestCone U
  let J := sliceExtensionTotalComparison F
  let a : map (s ≫ t) ⋙ J ⟶ (Functor.const _).obj (L.obj U) :=
    { app := fun x => e.hom.app ((map s).obj x) ≫ L.map (g x)
      naturality := by
        intro x z k
        have hk : K.map k ≫ g z = g x := hnat k
        have hm := Functor.congr_hom (Pseudofunctor.CoGrothendieck.map_comp_eq
          (F := D) (G := (schemeStack S).toSchPseudofunctor) (H := sliceExtension F) s t) k
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hm
        change J.map ((map (s ≫ t)).map k) ≫ e.hom.app ((map s).obj z) ≫ L.map (g z) =
          (e.hom.app ((map s).obj x) ≫ L.map (g x)) ≫ 𝟙 _
        rw [hm, Category.comp_id]
        exact (e.hom.naturality_assoc ((map s).map k) (L.map (g z))).trans
          (congrArg (e.hom.app ((map s).obj x) ≫ ·) ((L.map_comp (K.map k) (g z)).symm.trans (congrArg L.map hk))) }
  refine ⟨a, fun x => ⟨g x, rfl, hg x⟩, fun x => ?_⟩
  exact markedSectionProjection F L d hd U B p y ε hε
    (e.hom.app ((map s).obj x)) (he _) (g x) x.fiber.down.as (hg x) ((map (s ≫ t)).obj x).fiber.2

end HodgeAtoms.Stack
