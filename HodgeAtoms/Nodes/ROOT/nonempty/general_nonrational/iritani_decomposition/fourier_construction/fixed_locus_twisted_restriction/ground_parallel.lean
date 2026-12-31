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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ground_double
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ground_refine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

attribute [local instance] CategoryTheory.uliftCategory

local notation "SchemeMap" k:arg =>
  HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)


local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

/-- Lift two comparisons simultaneously by presenting the translated first
atlas over the second copy of the same atlas. -/
theorem bigJFixed_ground_parallel {X : StackInGroupoids.{0}} {S : Scheme.{0}}
    {p : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X) (τ : StackInGroupoids.Hom X X)
    (J : RelativeDmCotangentPresentation p) (hj : J.base = schemeStackSmoothAtlas S)
    (w₀ : (𝟙 St[X] ≫ p : St[X] ⟶ St[schemeStack S]) ≅ p ≫ 𝟙 St[schemeStack S])
    (w₁ : (τ ≫ p : St[X] ⟶ St[schemeStack S]) ≅ p ≫ 𝟙 St[schemeStack S])
    {T0 : Scheme.{0}} (a : St[schemeStack T0] ⟶ St[X])
    (b₀ b₁ : St[schemeStack T0] ⟶ St[schemeStack J.source.U])
    (E₀ : b₀ ≫ J.source.map ≅ a ≫ 𝟙 St[X]) (E₁ : b₁ ≫ J.source.map ≅ a ≫ τ) :
    ∃ (K : RelativeDmCotangentPresentation p) (hk : K.base = schemeStackSmoothAtlas S)
      (A₀ : RelativeDmCotangentPresentationMap J K (𝟙 St[X]) (𝟙 _) w₀)
      (A₁ : RelativeDmCotangentPresentationMap J K τ (𝟙 _) w₁),
      A₀.baseMap = eqToHom (congrArg SmoothAtlas.U (hk.trans hj.symm)) ∧
      A₁.baseMap = eqToHom (congrArg SmoothAtlas.U (hk.trans hj.symm)) ∧
      ∃ (V : Scheme.{0}) (v : V ⟶ T0) (k : V ⟶ K.source.U),
      Etale v ∧ Surjective v ∧
      ∃ (x : SchemeMap k ≫ K.source.map ≅ SchemeMap v ≫ a)
        (y₀ : SchemeMap k ≫ SchemeMap A₀.sourceMap ≅ SchemeMap v ≫ b₀)
        (y₁ : SchemeMap k ≫ SchemeMap A₁.sourceMap ≅ SchemeMap v ≫ b₁),
      ((α_ (SchemeMap k) (SchemeMap A₀.sourceMap) J.source.map) ≪≫
        ((SchemeMap k) ◁ᵢ A₀.sourceComm) ≪≫ (α_ (SchemeMap k) K.source.map (𝟙 St[X])).symm ≪≫ (x ▷ᵢ (𝟙 St[X])) =
      (y₀ ▷ᵢ J.source.map) ≪≫ (α_ (SchemeMap v) b₀ J.source.map) ≪≫
        ((SchemeMap v) ◁ᵢ E₀) ≪≫ (α_ (SchemeMap v) a (𝟙 St[X])).symm) ∧
      (α_ (SchemeMap k) (SchemeMap A₁.sourceMap) J.source.map) ≪≫
        ((SchemeMap k) ◁ᵢ A₁.sourceComm) ≪≫ (α_ (SchemeMap k) K.source.map τ).symm ≪≫ (x ▷ᵢ τ) =
      (y₁ ▷ᵢ J.source.map) ≪≫ (α_ (SchemeMap v) b₁ J.source.map) ≪≫
        ((SchemeMap v) ◁ᵢ E₁) ≪≫ (α_ (SchemeMap v) a τ).symm := by
  let f : StackInGroupoids.Hom (schemeStack J.source.U) X := J.source.map.vcomp τ
  have ht : ∃ T : RelativeDmCotangentPresentation f, T.base = J.source :=
    ⟨_,RelativeDmCotangentPresentation.ofSmoothAtlas_base (schemeStack_isDeligneMumford _)
      hX.isAlgebraicStack J.source⟩
  obtain ⟨⟨b,t,m₁,e,co⟩,hb⟩ := ht
  change b = J.source at hb
  subst b
  have het : IsRepresentableWith (HoldsViaSome @Etale) t.map := by
    obtain ⟨r,ex,_,_,hr,_⟩ := co
    exact isRepresentableWith_of_iso ex (compositionRepresentableEtale _ _ hr
      (twoFibreProductFst_isRepresentableWith f J.source.map (bigJFixed_ground_etale J hj)))
  have et := compositionRepresentableEtale _ _ het (bigJFixed_ground_etale J hj)
  have sur := compositionRepresentableSurjective _ _ het t.isSurjective J.source.isSurjective
  obtain ⟨⟨B,⟨W,m,sm,su⟩,l,cc,cv⟩,hk,hU,hm⟩ := bigJFixed_etale_pinned p _ et sur
  change W = t.U at hU
  subst W
  change HEq m (t.map.vcomp J.source.map) at hm
  obtain rfl := eq_of_heq hm
  change B = schemeStackSmoothAtlas S at hk
  let K : RelativeDmCotangentPresentation p := ⟨B,⟨t.U,t.map.vcomp J.source.map,sm,su⟩,l,cc,cv⟩
  have hb : B = J.base := hk.trans hj.symm
  have eb : SchemeMap (eqToHom (congrArg SmoothAtlas.U hb)) ≫ J.base.map ≅ B.map ≫
      𝟙 (schemeStack S).toSchPseudofunctor := by
    clear K hk
    subst B
    let u : SchemeMap (𝟙 J.base.U) ≅ 𝟙 _ :=
      eqToIso (congrArg (fun s => ofPresheafHom s) (yoneda.map_id J.base.U)) ≪≫
        Pseudofunctor.ofPresheafMapId (yoneda.obj J.base.U)
    exact Bicategory.whiskerRightIso u J.base.map ≪≫ Bicategory.leftUnitor (B := SchPseudofunctor.{0}) J.base.map ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) J.base.map).symm
  obtain ⟨m₀,⟨d⟩⟩ := exists_schemeStackMap_iso t.map
  rw [HodgeAtoms.schemeStackMap_def] at d
  let D : SchemeMap m₀ ≅ t.map := d.symm
  let j : St[schemeStack J.source.U] ⟶ St[X] := J.source.map
  let e₀ := (D ▷ᵢ j) ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (t.map.vcomp j)).symm
  let e₁ := e ≪≫ (Bicategory.associator (B := SchPseudofunctor.{0}) t.map j τ).symm
  obtain ⟨A₀,h₀,l₀,z₀⟩ := bigJFixed_ground_map (I := K) (A := J) w₀ hj m₀ e₀ _ eb
  obtain ⟨A₁,h₁,l₁,z₁⟩ := bigJFixed_ground_map (I := K) (A := J) w₁ hj m₁ e₁ _ eb
  refine ⟨K,hk,A₀,A₁,h₀,h₁,?_⟩
  rcases A₀ with ⟨p₀,_,r₀,_,_,_⟩
  rcases A₁ with ⟨p₁,_,r₁,_,_,_⟩
  change p₀ = m₀ at l₀
  change p₁ = m₁ at l₁
  subst p₀ p₁
  have hr₀ : r₀ = e₀ := eq_of_heq z₀
  have hr₁ : r₁ = e₁ := eq_of_heq z₁
  subst r₀ r₁
  let T : RelativeDmCotangentPresentation f := ⟨J.source,t,m₁,e,co⟩
  let E := E₁ ≪≫ ((E₀ ≪≫ ρ_ a) ▷ᵢ τ).symm ≪≫ (α_ b₀ j τ)
  obtain ⟨V,v,k,hv,hs,u,y,H⟩ := bigJFixed_ground_refine T b₀ b₁ E
  let x := (α_ (SchemeMap k) t.map j).symm ≪≫ (u ▷ᵢ j) ≪≫ (α_ (SchemeMap v) b₀ j) ≪≫
    (SchemeMap v ◁ᵢ (E₀ ≪≫ ρ_ a))
  refine ⟨V,v,k,hv,hs,x,(SchemeMap k ◁ᵢ D) ≪≫ u,y,?_⟩
  exact bigJFixed_ground_double (C := SchPseudofunctor.{0}) (SchemeMap v) (SchemeMap k)
    (SchemeMap m₀) (SchemeMap m₁) t.map b₀ b₁ j a τ D e E₀ E₁ u y H

end HodgeAtoms.Stack
