module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_atlas_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.Concepts.smooth_atlas_module_restriction_public.smoothStackEtaleChartComp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal

public section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

attribute [local instance] CategoryTheory.uliftCategory

local notation "SchemeMap" k:arg =>
  HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

/-- Transport two compatible pairs of projections across an arrow of the fibre product. -/
theorem bigJFixed_ground_point {Y C X : Type*} [Category* Y] [Category* C] [Category* X]
    (F : Y ⥤ X) (G : C ⥤ X) {a b y z : Y} {c d p q : C}
    (i : a ⟶ y) (ii : y ⟶ a) (j : c ⟶ p) (jj : p ⟶ c)
    (i' : b ⟶ z) (j' : d ⟶ q)
    (f : a ⟶ b) (g : c ⟶ d) (t : F.obj a ⟶ G.obj c) (u : F.obj b ⟶ G.obj d)
    (e : G.obj p ⟶ F.obj y) (ei : F.obj y ⟶ G.obj p)
    (r : G.obj q ⟶ F.obj z) (ri : F.obj z ⟶ G.obj q)
    (hi : ii ≫ i = 𝟙 _) (hj : j ≫ jj = 𝟙 _) (he : e ≫ ei = 𝟙 _) (hr : ri ≫ r = 𝟙 _)
    (h : F.map i ≫ ei = t ≫ G.map j) (k : F.map i' ≫ ri = u ≫ G.map j')
    (n : F.map f ≫ u = t ≫ G.map g) :
    e ≫ F.map (ii ≫ 𝟙 _ ≫ f ≫ 𝟙 _ ≫ i') =
      G.map (jj ≫ 𝟙 _ ≫ g ≫ 𝟙 _ ≫ j') ≫ r := by
  have hh : F.map ii ≫ t = ei ≫ G.map jj := by
    calc
      _ = F.map ii ≫ (t ≫ G.map j) ≫ G.map jj := by
        rw [Category.assoc, ← G.map_comp, hj, G.map_id, Category.comp_id]
      _ = _ := by rw [← h, Category.assoc, ← Category.assoc, ← F.map_comp, hi, F.map_id, Category.id_comp]
  have kk : F.map i' = u ≫ G.map j' ≫ r := by
    rw [← Category.assoc, ← k,Category.assoc,hr,Category.comp_id]
  simp only [Category.id_comp,Functor.map_comp,kk]
  rw [← Category.assoc (F.map f),n,← Category.assoc (F.map ii),← Category.assoc (F.map ii),hh]
  simp only [Category.assoc]
  rw [← Category.assoc e, he, Category.id_comp]

/-- A comparison of maps to a two-fibre product respects the two specified chart cells. -/
theorem bigJFixed_ground_cell {Y C X Z U V W : SchPseudofunctor.{0}}
    (F : Y ⟶ X) (G : C ⟶ X) (p : Z ⟶ Y) (q : Z ⟶ C) (θ : p ≫ F ≅ q ≫ G)
    (r : U ⟶ Z) (a : U ⟶ Y) (b : U ⟶ C) (i : r ≫ p ≅ a) (j : r ≫ q ≅ b)
    (e : b ≫ G ≅ a ≫ F)
    (h : (i ▷ᵢ F) ≪≫ e.symm = (α_ r p F) ≪≫ (r ◁ᵢ θ) ≪≫ (α_ r q G).symm ≪≫ (j ▷ᵢ G))
    (s : V ⟶ Z) (a' : V ⟶ Y) (b' : V ⟶ C) (i' : s ≫ p ≅ a') (j' : s ≫ q ≅ b')
    (e' : b' ≫ G ≅ a' ≫ F)
    (k : i'.hom ▷ F ≫ e'.inv = (α_ s p F).hom ≫ s ◁ θ.hom ≫ (α_ s q G).inv ≫ j'.hom ▷ G)
    (l : W ⟶ U) (v : W ⟶ V) (γ : l ≫ r ≅ v ≫ s) :
    ∃ (x : l ≫ a ≅ v ≫ a') (y : l ≫ b ≅ v ≫ b'),
      (α_ l b G) ≪≫ (l ◁ᵢ e) ≪≫ (α_ l a F).symm ≪≫ (x ▷ᵢ F) =
        (y ▷ᵢ G) ≪≫ (α_ v b' G) ≪≫ (v ◁ᵢ e') ≪≫ (α_ v a' F).symm := by
  refine ⟨(l ◁ᵢ i.symm) ≪≫ (α_ l r p).symm ≪≫ (γ ▷ᵢ p) ≪≫ (α_ v s p) ≪≫ (v ◁ᵢ i'),
    (l ◁ᵢ j.symm) ≪≫ (α_ l r q).symm ≪≫ (γ ▷ᵢ q) ≪≫ (α_ v s q) ≪≫ (v ◁ᵢ j'), ?_⟩
  apply Iso.ext
  ext B m
  let x := (l.app B).toFunctor.obj m
  let y := (v.app B).toFunctor.obj m
  let z := (γ.hom.as.app B).toNatTrans.app m
  have h₀ := congrArg (fun η => (η.hom.as.app B).toNatTrans.app x) h
  have h₁ := congrArg (fun η => (η.as.app B).toNatTrans.app y) k
  change (F.app B).toFunctor.map ((i.hom.as.app B).toNatTrans.app x) ≫ (e.inv.as.app B).toNatTrans.app x =
    𝟙 _ ≫ (θ.hom.as.app B).toNatTrans.app ((r.app B).toFunctor.obj x) ≫ 𝟙 _ ≫
    (G.app B).toFunctor.map ((j.hom.as.app B).toNatTrans.app x) at h₀
  change (F.app B).toFunctor.map ((i'.hom.as.app B).toNatTrans.app y) ≫ (e'.inv.as.app B).toNatTrans.app y =
    𝟙 _ ≫ (θ.hom.as.app B).toNatTrans.app ((s.app B).toFunctor.obj y) ≫ 𝟙 _ ≫
    (G.app B).toFunctor.map ((j'.hom.as.app B).toNatTrans.app y) at h₁
  simp only [Category.id_comp] at h₀ h₁
  have hh := bigJFixed_ground_point (F.app B).toFunctor (G.app B).toFunctor
    _ ((i.inv.as.app B).toNatTrans.app x) _ ((j.inv.as.app B).toNatTrans.app x) _ _
    ((p.app B).toFunctor.map z) ((q.app B).toFunctor.map z) _ _
    ((e.hom.as.app B).toNatTrans.app x) _ ((e'.hom.as.app B).toNatTrans.app y) _
    (congrArg (fun η => (η.as.app B).toNatTrans.app x) i.inv_hom_id)
    (congrArg (fun η => (η.as.app B).toNatTrans.app x) j.hom_inv_id)
    (congrArg (fun η => (η.as.app B).toNatTrans.app x) e.hom_inv_id)
    (congrArg (fun η => (η.as.app B).toNatTrans.app y) e'.inv_hom_id)
    h₀ h₁ ((θ.hom.as.app B).toNatTrans.naturality z)
  exact (Category.id_comp _).trans ((congrArg (_ ≫ ·) (Category.id_comp _)).trans
    (hh.trans (congrArg (_ ≫ ·) ((Category.id_comp _).symm.trans
      (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm)))))
end HodgeAtoms.Stack
