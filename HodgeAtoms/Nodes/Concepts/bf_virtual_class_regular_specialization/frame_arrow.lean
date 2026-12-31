module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_change
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.pointArrowLift
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.surjection_independence.cell_component
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness

public section
open CategoryTheory AlgebraicGeometry Opposite Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map)
namespace HodgeAtoms.Stack

set_option quotPrecheck false
local notation "sch(" f ")" => (show (schemeStack _).toSchPseudofunctor ⟶ (schemeStack _).toSchPseudofunctor from schemeStackMap f)
local notation "η(" U ")" => (⟨U, ⟨⟨𝟙 U⟩⟩⟩ : (schemeStack U).toSchPseudofunctor.CoGrothendieck)
local notation "ar(" A "," t "," f "," e ")" => ((coGrothendieckMapIso e).hom.app η(A) ≫
  (map t).map (schemeStackHomT (A) (𝟙 (A) ≫ f)))

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the pasted source comparison is composition of the
two corresponding arrows of test points. -/
theorem regularSpecialization_frameArrow {X : StackInGroupoids.{0}} {A B C : Scheme.{0}}
    (t : (schemeStack A).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (j : (schemeStack B).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (k : (schemeStack C).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (f : A ⟶ B) (g : B ⟶ C)
    (a : t ≅ sch(f) ≫ j) (b : j ≅ sch(g) ≫ k) :
    let c := whiskerRightIso (coneSchemeMapComp f g) k ≪≫
      (α_ sch(f) sch(g) k) ≪≫
      whiskerLeftIso sch(f) b.symm ≪≫ a.symm
    ar(A,j,f,a) ≫ ar(B,k,g,b) = ar(A,k,f ≫ g,c.symm) := by
  intro c
  let i := schemeStackHomT A (𝟙 A ≫ f)
  let l := schemeStackHomT B (𝟙 B ≫ g)
  let m := schemeStackHomT A (𝟙 A ≫ (f ≫ g))
  let d := coneSchemeMapComp f g
  have hm : (map (schemeStackMap g)).map i ≫ l =
      (coGrothendieckMapIso d.symm).hom.app η(A) ≫ m := by
    apply schemeStack_arrow_ext
    simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, coGrothendieckMapIso_hom_app,
      Pseudofunctor.CoGrothendieck.ι_map_base, Pseudofunctor.CoGrothendieck.map_map_base, i, l, m,
      schemeStackHomT_base, Category.id_comp]
    exact (Category.id_comp (f ≫ g)).symm
  have ha : (coGrothendieckMapIso c.symm).hom.app η(A) =
      (coGrothendieckMapIso a).hom.app η(A) ≫
      (coGrothendieckMapIso b).hom.app ((map (schemeStackMap f)).obj η(A)) ≫
      (map k).map ((coGrothendieckMapIso d.symm).hom.app η(A)) := by
    simp only [coGrothendieckMapIso_hom_app, Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι,
      c, d, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
      Iso.symm_inv, Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app, Pseudofunctor.StrongTrans.whiskerRight_as_app,
      CategoryTheory.Cat.Hom.toNatTrans_comp, NatTrans.comp_app, CategoryTheory.Cat.whiskerRight_app,
      CategoryTheory.Cat.whiskerLeft_app, Functor.map_comp, Category.assoc]
    erw [Pseudofunctor.StrongTrans.associator_inv_as_app, CategoryTheory.Cat.associator_inv_app,
      eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp]
    rfl
  have hn := (coGrothendieckMapIso b).hom.naturality i
  erw [map_vcomp_map (schemeStackMap g) k i] at hn
  rw [ha]
  simp only [Category.assoc]
  erw [← Category.assoc ((map j).map i), hn, Category.assoc, ← Functor.map_comp, hm,
    Functor.map_comp]
  rfl
end HodgeAtoms.Stack
