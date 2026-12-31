module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.stack_vector_bundle_projection_base_change
public import HodgeAtoms.Nodes.def.chow.virtual_localization.stack_conormal_surjection.scheme_point_object
public import HodgeAtoms.Nodes.def.stack_layer.scheme_stack_hom_t.api
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.scheme_stack_arrows

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck (map ι)
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.Stack (twoFiberProduct)
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- A pair of arrows to chart objects specifies a fibre-product point. Every arrow
into that point recovers both marked arrows with a common change of source. -/
theorem coneSpecialization_markedCell {X : StackInGroupoids.{0}} {C D T : Scheme.{0}}
    (L : StackInGroupoids.Hom (schemeStack C) X) (A : StackInGroupoids.Hom (schemeStack D) X)
    (o : X.toSchPseudofunctor.obj ⟨op T⟩)
    (f : (⟨T, o⟩ : X.toSchPseudofunctor.CoGrothendieck) ⟶ schemePointObject L)
    (g : (⟨T, o⟩ : X.toSchPseudofunctor.CoGrothendieck) ⟶ schemePointObject A) :
    ∃ e : (L.app ⟨op T⟩).toFunctor.obj ⟨⟨f.base⟩⟩ ≅ (A.app ⟨op T⟩).toFunctor.obj ⟨⟨g.base⟩⟩,
      let z : (twoFiberProduct.{1,0} L A).CoGrothendieck := ⟨T, ⟨⟨⟨f.base⟩⟩, ⟨⟨g.base⟩⟩, e⟩⟩
      ∀ {w : (twoFiberProduct.{1,0} L A).CoGrothendieck} (m : w ⟶ z),
        let p := (map (twoFiberProduct.fst L A)).map m
        let q := (map (twoFiberProduct.snd L A)).map m
        ∃ δ : (map A).obj ((map (twoFiberProduct.snd L A)).obj w) ⟶ ⟨T, o⟩,
          δ.base = m.base ∧
          δ ≫ f = (ι X.toSchPseudofunctor w.base).map w.fiber.iso.inv ≫
            (map L).map (p ≫ schemeStackHomT T f.base) ∧
          δ ≫ g = (map A).map (q ≫ schemeStackHomT T g.base) := by
  let i := ι X.toSchPseudofunctor T
  let l := (map L).map (schemeStackHomT T f.base)
  let a := (map A).map (schemeStackHomT T g.base)
  obtain ⟨u, hu, eu⟩ := StackBigFlatSite.factor_over _ X.isGroupoid f l (𝟙 T)
    ((Category.id_comp _).trans (schemeStackHomT_base T f.base))
  obtain ⟨v, hv, ev⟩ := StackBigFlatSite.factor_over _ X.isGroupoid g a (𝟙 T)
    ((Category.id_comp _).trans (schemeStackHomT_base T g.base))
  obtain ⟨j, hj⟩ := exists_ι_map_of_base_eq_id u hu
  obtain ⟨k, hk⟩ := exists_ι_map_of_base_eq_id v hv
  let _ := X.isGroupoid T
  let e := (asIso j).symm ≪≫ asIso k
  refine ⟨e, ?_⟩
  intro z w m p q
  let _ : ∀ U, IsGroupoid (X.toSchPseudofunctor.obj U) := fun U => X.isGroupoid U.as.unop
  obtain ⟨γ, hγ, -, -, -⟩ := coGrothendieck_twoFiberProduct_marked L A
  have nat := γ.hom.naturality m
  rw [hγ, hγ] at nat
  change (map L).map p ≫ i.map e.hom =
    (ι X.toSchPseudofunctor w.base).map w.fiber.iso.hom ≫ (map A).map q at nat
  let δ := (map A).map q ≫ i.map (asIso k).inv
  refine ⟨δ, Category.comp_id _, ?_, ?_⟩
  · have h : (ι X.toSchPseudofunctor w.base).map w.fiber.iso.inv ≫ (map L).map p =
        (map A).map q ≫ i.map e.inv := by
      apply (cancel_mono (i.map e.hom)).mp
      rw [Category.assoc, nat, ← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc, ← Functor.map_comp,
        Iso.inv_hom_id, CategoryTheory.Functor.map_id]
      exact (Category.comp_id _).symm
    rw [Functor.map_comp, ← Category.assoc, h]
    refine (congrArg (δ ≫ ·) eu.symm).trans ?_
    rw [← hj]
    dsimp only [δ, e, Iso.trans_inv, Iso.symm_inv, asIso_hom, l, i]
    simp only [Functor.map_comp, Category.assoc]
  · rw [Functor.map_comp]
    refine (congrArg (δ ≫ ·) ev.symm).trans ?_
    rw [← hk]
    exact (Category.assoc _ _ _).trans (congrArg ((map A).map q ≫ ·)
      ((i.mapIso (asIso k)).inv_hom_id_assoc a))

end HodgeAtoms.Stack
