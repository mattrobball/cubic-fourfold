module


public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.etale_family_is_iso
public import HodgeAtoms.Nodes.def.chow.pointed_etale_chart_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.flat_pullback_compat.section_divisor_flat_pullback_local_orders.assemble_ge

public import HodgeAtoms.Nodes.def.stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
local notation "DM[" Z "]" => algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj Z)
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- A map of derived objects on a DM stack is invertible if its
pullback is invertible on representable étale charts meeting every
point. There is no finiteness requirement on the covering family. -/
theorem bigJFixed_etale_detect {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
    {A B : DerivedCategory (DifferentialStackModules Q)} (f : A ⟶ B)
    (cov : ∀ x : StackPoints Q, ∃ (V : Scheme.{0}) (q : StackInGroupoids.Hom (schemeStack V) Q),
      IsRepresentableWith (HoldsViaSome @Etale) q ∧
      (∃ y : V, StackPoints.ofScheme q y = x) ∧
      IsIso ((dmStackDerivedPullback q hQ DM[V]).map f)) : IsIso f := by
  obtain ⟨U,p,hp,hs⟩ := hQ.exists_etale_atlas
  refine dmStack_etaleDerived_isIso_of_atlasRefinement hQ p hp hs f fun x => ?_
  obtain ⟨V,q,hq,⟨y,hy⟩,hf⟩ := cov (StackPoints.ofScheme p x)
  obtain ⟨W,a,b,w,r,ha,_,hw,_,⟨h₁⟩,⟨h₂⟩⟩ :=
    pointedEtaleChartRefinement p q hp hq x y hy.symm
  refine ⟨W,a,(schemeStackMap b).vcomp q,ha,⟨w,hw⟩,?_,?_⟩
  · have cmp {V : Scheme.{0}} (b : W ⟶ V) (q : StackInGroupoids.Hom (schemeStack V) Q)
        (m : Pseudofunctor.StrongTrans.Modification r ((ofPresheafHom (yoneda.map b)).vcomp q)) :
        Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := St (schemeStack W)) (G := St Q)) r ((schemeStackMap b).vcomp q)) := by
      rw [schemeStackMap_def]
      exact nonempty_iso_of_modification (fun a => Q.isGroupoid_obj a) m
    obtain ⟨l⟩ := cmp a p h₁
    obtain ⟨s⟩ := cmp b q h₂
    exact ⟨l.symm ≪≫ s⟩
  · let e := dmDerivedPullbackCompIso q (schemeStackMap b) hQ DM[V] DM[W]
    have aux {C D : Type 2} [Category.{1} C] [Category.{1} D] {F G : C ⥤ D} (e : F ≅ G)
        {A B : C} (u : A ⟶ B) [IsIso (G.map u)] : IsIso (F.map u) := by
      have eq : F.map u = e.hom.app _ ≫ G.map u ≫ e.inv.app _ := by
        rw [← Category.assoc, ← e.hom.naturality, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
      rw [eq]
      infer_instance
    refine @aux _ _ _ _ _ _ e _ _ f ?_
    change IsIso ((dmStackDerivedPullback (schemeStackMap b) DM[V] DM[W]).map
      ((dmStackDerivedPullback q hQ DM[V]).map f))
    have push {C D : Type 2} [Category.{1} C] [Category.{1} D] (F : C ⥤ D)
        {U V : C} (u : U ⟶ V) (hu : IsIso u) : IsIso (F.map u) := by infer_instance
    exact push (dmStackDerivedPullback (schemeStackMap b) DM[V] DM[W]) _ hf

end HodgeAtoms.Stack
