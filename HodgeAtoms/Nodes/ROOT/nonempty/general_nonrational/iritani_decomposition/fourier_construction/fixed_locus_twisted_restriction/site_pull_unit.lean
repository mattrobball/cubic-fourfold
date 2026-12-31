module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_base_change.pullbackFunctor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.site_identity
import Mathlib.Data.Finset.Sort
public import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
public section
open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms.Stack
open SimplicialSpaceEtaleSite
set_option backward.isDefEq.respectTransparency false
local notation "P" => pullbackFunctor

/-- Between two pullbacks along the same diagram map, the projection
to the original étale object detects equality over a fixed degree. -/
theorem bigJFixed_site_pull_ext {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{0}}
    (a : X ⟶ Y) (U : SimplicialSpaceEtaleSite Y)
    {V : SimplicialSpaceEtaleSite X} (hv : V.obj.right = U.obj.right)
    (f g : V ⟶ (P a).obj U)
    (h : f.hom.left.hom ≫ pullback.snd (a.app U.obj.right).hom U.obj.hom.hom =
      g.hom.left.hom ≫ pullback.snd (a.app U.obj.right).hom U.obj.hom.hom) :
    f = g := by
  have sub (i j : SemiSimplexCategoryᵒᵖ) (e : i = j) (l r : i ⟶ j) : l = r := by
    subst j
    apply Quiver.Hom.unop_inj
    apply SemiSimplexCategory.hom_ext
    have hcard : (Finset.univ : Finset (Fin (i.unop.len + 1))).card = i.unop.len + 1 := by simp
    exact (Finset.orderEmbOfFin_unique' hcard (fun _ => Finset.mem_univ _)).trans
      (Finset.orderEmbOfFin_unique' hcard (fun _ => Finset.mem_univ _)).symm
  have hr := sub V.obj.right U.obj.right hv f.hom.right g.hom.right
  apply ObjectProperty.hom_ext
  apply CommaMorphism.ext
  · apply ObjectProperty.hom_ext
    apply pullback.hom_ext _ h
    have hf := congrArg (fun k => k.hom) f.hom.w
    have hg := congrArg (fun k => k.hom) g.hom.w
    rw [hr] at hf
    exact hf.trans hg.symm
  · exact hr

/-- Pullback by the identity acts as a two-sided unit for the
composition comparisons on the semisimplicial étale site. -/
theorem bigJFixed_site_pull_unit (X : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{0}) :
    ∃ e : P (𝟙 X) ≅ 𝟭 _, (∀ U,
      (e.hom.app U).hom.left.hom = pullback.snd ((𝟙 X : X ⟶ X).app U.obj.right).hom U.obj.hom.hom) ∧
    (∀ {Y} (a : X ⟶ Y), pullbackFunctorCompIso a (𝟙 X) ≪≫
      eqToIso (congrArg (fun f : X ⟶ Y => P f) (Category.id_comp a)) =
        Functor.isoWhiskerLeft (P a) e ≪≫ (P a).rightUnitor) ∧
    (∀ {Y} (b : Y ⟶ X), pullbackFunctorCompIso (𝟙 X) b ≪≫
      eqToIso (congrArg (fun f : Y ⟶ X => P f) (Category.comp_id b)) =
        Functor.isoWhiskerRight e (P b) ≪≫ (P b).leftUnitor) := by
  obtain ⟨e,he⟩ := pullbackFunctor_identityIso X
  refine ⟨e,he,?_,?_⟩
  · intro Y a
    apply Iso.ext
    apply NatTrans.ext
    funext U
    apply bigJFixed_site_pull_ext a U rfl
    change (((pullbackFunctorCompIso a (𝟙 X)).hom.app U).hom.left.hom ≫
      ((eqToIso (congrArg pullbackFunctor (Category.id_comp a))).hom.app U).hom.left.hom) ≫ _ =
      ((e.hom.app ((P a).obj U)).hom.left.hom ≫ 𝟙 _) ≫ _
    erw [Category.assoc,pullbackFunctor_transport_snd (Category.id_comp a) U,
      pullbackFunctorCompIso_hom_app_left,pullbackRightPullbackFstIso_hom_snd,
      Category.comp_id,he]
    rfl
  · intro Y b
    apply Iso.ext
    apply NatTrans.ext
    funext U
    apply bigJFixed_site_pull_ext b U rfl
    change (((pullbackFunctorCompIso (𝟙 X) b).hom.app U).hom.left.hom ≫
      ((eqToIso (congrArg pullbackFunctor (Category.comp_id b))).hom.app U).hom.left.hom) ≫ _ =
      (((P b).map (e.hom.app U)).hom.left.hom ≫ 𝟙 _) ≫ _
    erw [Category.assoc,pullbackFunctor_transport_snd (Category.comp_id b) U,
      pullbackFunctorCompIso_hom_app_left,pullbackRightPullbackFstIso_hom_snd,
      Category.comp_id,pullbackFunctor_map_left_snd,he]
    rfl
end HodgeAtoms.Stack
