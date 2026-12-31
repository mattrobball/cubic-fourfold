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

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.refine_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_conormal_square.descent_square
public section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

attribute [local instance] CategoryTheory.uliftCategory

local notation "SchemeMap" k:arg =>
  HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)



set_option backward.isDefEq.respectTransparency false
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- A chart over the same base induces an identity-square lift
with the specified coordinate and source comparison. -/
theorem bigJFixed_refine_lift {X S : StackInGroupoids.{u}}
    {f : St X ⟶ St S} (A B : RelativeDmCotangentPresentation f)
    (hb : B.base = A.base)
    (m : B.source.U ⟶ A.base.U)
    (C : SchemeMap m ≫ A.base.map ≅ B.source.map ≫ f)
    (hm : HEq B.chartMap m) (hC : HEq B.chartComm C)
    (v : B.source.U ⟶ A.source.U) (t : SchemeMap v ≫ A.source.map ≅ B.source.map)
    (hv : v ≫ A.chartMap = m)
    (D : SchemeMap v ≫ SchemeMap A.chartMap ≅ SchemeMap m)
    (hc : (α_ (SchemeMap v) (SchemeMap A.chartMap) A.base.map) ≪≫
      whiskerLeftIso (SchemeMap v) A.chartComm ≪≫ (α_ (SchemeMap v) A.source.map f).symm ≪≫
      whiskerRightIso t f = whiskerRightIso D A.base.map ≪≫ C) :
    let u : (SchemeMap (𝟙 A.base.U) : St (schemeStack A.base.U) ⟶ St (schemeStack A.base.U)) ≅ 𝟙 _ :=
      eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
        (yoneda.map_id A.base.U)) ≪≫ Pseudofunctor.ofPresheafMapId (yoneda.obj A.base.U)
    let z := whiskerRightIso u A.base.map ≪≫ (leftUnitor (B := SchPseudofunctor.{u}) A.base.map) ≪≫ (rightUnitor (B := SchPseudofunctor.{u}) A.base.map).symm
    ∃ P : RelativeDmCotangentPresentationMap A B (𝟙 (St X)) (𝟙 (St S)) ((λ_ f) ≪≫ (ρ_ f).symm),
      P.baseMap = eqToHom (congrArg SmoothAtlas.U hb) ∧ HEq P.baseComm z ∧
      P.sourceMap = v ∧ HEq P.sourceComm (t ≪≫ (rightUnitor (B := SchPseudofunctor.{u}) B.source.map).symm) := by
  intro u z
  cases B with
  | mk base src n c cov =>
    change base = A.base at hb
    subst base
    change HEq n m at hm
    cases eq_of_heq hm
    cases eq_of_heq hC
    refine ⟨⟨v,𝟙 _,t ≪≫ (rightUnitor (B := SchPseudofunctor.{u}) src.map).symm,z,hv.trans (Category.comp_id _).symm,?_⟩,
      rfl,HEq.rfl,rfl,HEq.rfl⟩
    intro k l p q cc d
    have ht := bigJFixed_refine_cell (SchemeMap v) (SchemeMap (𝟙 A.base.U))
      (SchemeMap A.chartMap) (SchemeMap n) A.source.map src.map A.base.map f t u A.chartComm c D
      d (iso_to_schemeStack_eq (S := schemeStack src.U) _ _) hc
    dsimp only at ht ⊢
    simp only [Iso.trans_assoc] at ht ⊢
    exact ht

end HodgeAtoms.Stack
