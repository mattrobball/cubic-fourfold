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

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ground_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ground_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas.api
public section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

attribute [local instance] CategoryTheory.uliftCategory

local notation "SchemeMap" k:arg =>
  HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

/-- Use a presentation of the comparison morphism over the original source atlas
as the absolute source atlas, keeping its chart and cell. -/
theorem bigJFixed_ground_cover {X Y : StackInGroupoids.{0}} {S : Scheme.{0}}
    {p : StackInGroupoids.Hom X (schemeStack S)} {q : StackInGroupoids.Hom Y (schemeStack S)}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (τ : StackInGroupoids.Hom Y X)
    (J : RelativeDmCotangentPresentation p) (hj : J.base = schemeStackSmoothAtlas S)
    (w : (τ ≫ p : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅
      q ≫ 𝟙 (schemeStack S).toSchPseudofunctor) :
    ∃ (K : RelativeDmCotangentPresentation q) (hk : K.base = schemeStackSmoothAtlas S)
      (A : RelativeDmCotangentPresentationMap J K τ (𝟙 _) w),
      A.baseMap = eqToHom (congrArg SmoothAtlas.U (hk.trans hj.symm)) ∧
      ∃ T : RelativeDmCotangentPresentation τ, T.base = J.source ∧ T.source = K.source ∧
        HEq T.chartMap A.sourceMap ∧ HEq T.chartComm A.sourceComm := by
  have ht : ∃ T : RelativeDmCotangentPresentation τ, T.base = J.source :=
    ⟨_,RelativeDmCotangentPresentation.ofSmoothAtlas_base hY hX.isAlgebraicStack J.source⟩
  obtain ⟨⟨b,t,k,e,co⟩,hb⟩ := ht
  change b = J.source at hb
  subst b
  have het : IsRepresentableWith (HoldsViaSome @Etale) t.map := by
    obtain ⟨r,ex,_,_,hr,_⟩ := co
    exact isRepresentableWith_of_iso ex (compositionRepresentableEtale _ _ hr
      (twoFibreProductFst_isRepresentableWith τ J.source.map (bigJFixed_ground_etale J hj)))
  obtain ⟨⟨B,⟨W,m,sm,su⟩,l,cc,cv⟩,hk,hU,hm⟩ := bigJFixed_etale_pinned q t.map het t.isSurjective
  change W = t.U at hU
  subst W
  change HEq m t.map at hm
  obtain rfl := eq_of_heq hm
  change B = schemeStackSmoothAtlas S at hk
  let K : RelativeDmCotangentPresentation q := ⟨B,t,l,cc,cv⟩
  have hb : B = J.base := hk.trans hj.symm
  have eb : SchemeMap (eqToHom (congrArg SmoothAtlas.U hb)) ≫ J.base.map ≅ B.map ≫
      𝟙 (schemeStack S).toSchPseudofunctor := by
    clear K hk
    subst B
    let u : SchemeMap (𝟙 J.base.U) ≅ 𝟙 _ :=
      eqToIso (congrArg (fun s => ofPresheafHom s) (yoneda.map_id J.base.U)) ≪≫
        Pseudofunctor.ofPresheafMapId (yoneda.obj J.base.U)
    exact Bicategory.whiskerRightIso u J.base.map ≪≫ Bicategory.leftUnitor (B := SchPseudofunctor.{0}) J.base.map ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) J.base.map).symm
  obtain ⟨A,ha,hl,he⟩ := bigJFixed_ground_map (I := K) (A := J) w hj k e _ eb
  refine ⟨K,hk,A,ha,?_⟩
  cases A with
  | mk a b z y _ _ =>
    change a = k at hl
    subst a
    change HEq z e at he
    have heq : z = e := eq_of_heq he
    subst z
    exact ⟨⟨J.source,t,k,e,co⟩,rfl,rfl,HEq.rfl,HEq.rfl⟩
end HodgeAtoms.Stack
