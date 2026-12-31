module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.CategoryTheory.Adjunction.Mates
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_component
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_arrow_fiber_coherence
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.CategoryTheory.Sites.Descent.Yoneda
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.zariski_lifted_structure_sheaf
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_test_point_arrow_public.projectiveBundlePoint
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor


@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Bicategory
open HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans
attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

universe u



set_option backward.isDefEq.respectTransparency false in
/-- The modification arising from an arrow of scheme test objects. -/
@[blueprint "projective_bundle_test_point_arrow"]
theorem projectiveBundlePointIso_exists {Y : StackInGroupoids.{u}}
    {x' x : Y.toSchPseudofunctor.CoGrothendieck} (a : x' ⟶ x) :
    ∃ e : (show (schemeStack x'.base).toSchPseudofunctor ⟶ Y.toSchPseudofunctor
                from projectiveBundlePoint x') ≅
              (schemeStackMap a.base).vcomp (projectiveBundlePoint x),
      ∀ (T : Scheme.{u}ᵒᵖ)
        (k : (schemeStack x'.base).toSchPseudofunctor.obj ⟨T⟩),
        let b := (pt (yoneda.obj x'.base) (T := T.unop) k).op.toLoc
        HEq ((e.hom.as.app ⟨T⟩).toNatTrans.app k)
          (
          (Y.toSchPseudofunctor.map b).toFunctor.map a.fiber ≫
            (Y.toSchPseudofunctor.mapComp a.base.op.toLoc b).inv.toNatTrans.app x.fiber) := by
  refine ⟨?_, ?_⟩
  · refine Pseudofunctor.StrongTrans.isoMk ?_ ?_
    · intro T
      refine Cat.Hom.isoMk (NatIso.ofComponents ?_ ?_)
      · intro k
        let b := (pt (yoneda.obj x'.base) (T := T.as.unop) k).op.toLoc
        exact asIso
          ((Y.toSchPseudofunctor.map b).toFunctor.map a.fiber ≫
            (Y.toSchPseudofunctor.mapComp a.base.op.toLoc b).inv.toNatTrans.app x.fiber)
      · intro k k' f
        have hk : k = k' := congrArg (fun g => ULift.up (Discrete.mk g))
          (hom_eq (yoneda.obj x'.base) f)
        subst k'
        have hsub : Subsingleton (k ⟶ k) :=
          inferInstanceAs (Subsingleton
            ((show ULift (Discrete (T.as.unop ⟶ x'.base)) from k).down ⟶
              (show ULift (Discrete (T.as.unop ⟶ x'.base)) from k).down))
        have hf : f = 𝟙 k := hsub.elim _ _
        subst f
        let b := (pt (yoneda.obj x'.base) (T := T.as.unop) k).op.toLoc
        let u := (Y.toSchPseudofunctor.map b).toFunctor.map a.fiber ≫
          (Y.toSchPseudofunctor.mapComp a.base.op.toLoc b).inv.toNatTrans.app x.fiber
        have h1 : (((Pseudofunctor.StrongTrans.toOplax (schemeStackMap a.base)).toOplax.app T).toFunctor ⋙
              ((Pseudofunctor.StrongTrans.toOplax (projectiveBundlePoint x)).toOplax.app T).toFunctor).map (𝟙 k) = 𝟙 _ :=
          CategoryTheory.Functor.map_id _ _
        have h2 : (ULift.downFunctor ⋙ Discrete.functor fun f => (Y.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x'.fiber).map (𝟙 k) = 𝟙 _ :=
          CategoryTheory.Functor.map_id _ _
        rw [h1, h2, Category.comp_id, Category.id_comp]
    · intro b c f
      unfold schemeStack schemeStackMap projectiveBundlePoint
      dsimp (config := { failIfUnchanged := false })
      cases f with
      | mk f =>
        ext k
        simp only [Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.Hom₂.comp_app]
        cases k with
        | up k =>
          cases k with
          | mk z =>
            have hcomp := schemeComposite_naturality_component Y.toSchPseudofunctor x.base x'.base
              (Pseudofunctor.yonedaPullbackObj Y.toSchPseudofunctor x.base x.fiber) a.base f z
            simp only [Quiver.Hom.toLoc] at hcomp
            rw [hcomp]
            simp only [CategoryTheory.Cat.Hom.isoMk_hom, CategoryTheory.NatTrans.toCatHom₂_toNatTrans,
              CategoryTheory.NatIso.ofComponents_hom_app, CategoryTheory.asIso_hom,
              CategoryTheory.Pseudofunctor.yonedaPullbackObj_app,
              CategoryTheory.Pseudofunctor.yonedaPullbackObj_naturality,
              CategoryTheory.Pseudofunctor.yonedaPullbackNaturality_hom_toNatTrans_app,
              CategoryTheory.Pseudofunctor.yonedaPullbackApp_toFunctor_map,
              CategoryTheory.Pseudofunctor.yonedaPullbackApp_toFunctor_obj,
              CategoryTheory.Pseudofunctor.mapComp', CategoryTheory.Pseudofunctor.mapComp'_eq_mapComp,
              eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]
            simp [pt, CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv, op_comp, Category.assoc,
              CategoryTheory.Pseudofunctor.mapComp'_hom_naturality,
              CategoryTheory.Pseudofunctor.mapComp'_inv_naturality,
              CategoryTheory.Pseudofunctor.mapComp_assoc_left_hom,
              CategoryTheory.Pseudofunctor.mapComp_assoc_left_inv,
              CategoryTheory.Pseudofunctor.mapComp_assoc_left_hom_app,
              CategoryTheory.Pseudofunctor.mapComp_assoc_left_inv_app]
            convert projectiveBundleArrowFiberCoherence a f.unop z using 1
            · rfl
            · have hbridge : (Y.toSchPseudofunctor.map₂
                  (α_ a.base.op.toLoc (Quiver.Hom.op z).toLoc f.unop.op.toLoc).inv).toNatTrans.app
                  x.fiber = 𝟙 _ := by
                have hα : (α_ a.base.op.toLoc (Quiver.Hom.op z).toLoc
                    f.unop.op.toLoc).inv = 𝟙 _ := rfl
                rw [hα]
                simp
              simp only [hbridge, Category.comp_id, Category.id_comp]
              rfl
            · erw [Category.id_comp]
              rfl
  · intro T k
    rfl

end HodgeAtoms.Stack
