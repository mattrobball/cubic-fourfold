module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.open_complement_pullback.fully_faithful_lift
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.open_lift
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.stratum_sets
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.stratum_lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_open_good
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_open_complement_representable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.proper_morphism_dm_stacks_points_closed
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed_immersion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_immersion_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_unique_component_length_one
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.zero_section_closed.open_immersion_fibre
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».stack_layer.flat_stack_hom_descent
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.rank_disjoint
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.range_isOpen

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] Pseudofunctor.StrongTrans.homCategory

universe u

set_option backward.isDefEq.respectTransparency false

/-- Let `w₁ : W₁ ⟶ Z` be a closed immersion and `j : W₀ ⟶ W₁` an open immersion, with composite
`w₀`. The complement `Z'` of the image of `W₁ ∖ W₀` is an open substack `p : Z' ⟶ Z` through which
`w₀` factors by a closed immersion `w'`; the base change of `W₁` to `Z'` is `W₀`, and so is the
base change of `W₀`. -/
theorem exists_open_separating {K : Type u} [Field K]
    {W₀ W₁ Z : StackOver (Spec (CommRingCat.of K))}
    {w₀ : StackOver.Hom W₀ Z} {w₁ : StackOver.Hom W₁ Z} {j : StackOver.Hom W₀ W₁}
    (hW₁ : IsSeparatedDMFiniteType W₁) (hZ : IsSeparatedDMFiniteType Z)
    (hw₁ : IsClosedImmersion w₁.left)
    (hj : representableOpenImmersion W₁.X.toSchPseudofunctor W₀.X.toSchPseudofunctor j.left)
    (c : (show W₀.X.toSchPseudofunctor ⟶ W₁.X.toSchPseudofunctor from j.left) ≫
        (show W₁.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w₁.left) ≅
      (show W₀.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w₀.left)) :
    ∃ (Z' : StackOver (Spec (CommRingCat.of K))) (_ : IsSeparatedDMFiniteType Z')
      (p : StackOver.Hom Z' Z) (w' : StackOver.Hom W₀ Z')
      (_ : representableOpenImmersion Z.X.toSchPseudofunctor Z'.X.toSchPseudofunctor p.left)
      (_ : IsClosedImmersion w'.left)
      (e : (show W₀.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w₀.left) ≅
        (show W₀.X.toSchPseudofunctor ⟶ Z'.X.toSchPseudofunctor from w'.left) ≫
          (show Z'.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from p.left)),
      (∀ b : Scheme.{u}ᵒᵖ,
        ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} w₁.left p.left j.left w'.left (c ≪≫ e)).app
          ⟨b⟩).toFunctor.IsEquivalence) ∧
      ∀ b : Scheme.{u}ᵒᵖ,
        ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} w₀.left p.left
          (𝟙 W₀.X.toSchPseudofunctor) w'.left (λ_ _ ≪≫ e)).app ⟨b⟩).toFunctor.IsEquivalence := by
  have hcomp : ∀ x, stackPointsMap w₁.left (stackPointsMap j.left x) = stackPointsMap w₀.left x :=
    congrFun (stackPointsMap_comp_of_iso j.left w₁.left w₀.left c)
  have hinj : Function.Injective (stackPointsMap w₁.left) :=
    @Topology.IsEmbedding.injective _ _ (_) (_) _ (stackPointsMap_isEmbedding_of_isClosedImmersion w₁.left hw₁)
  have hopen : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W₁.X)
      (Set.range (stackPointsMap j.left)) :=
    IntegralSubstack.representableOpenImmersion_points_range_isOpen j.left hj _
      (fun T t s => stackPointsMap_pointOfScheme t j.left s)
  have hcl : @IsClosed _ (dmFiniteTypeProperStacks.pointsTopology W₁.X)
      (Set.range (stackPointsMap j.left))ᶜ := by
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points W₁.X) :=
      dmFiniteTypeProperStacks.pointsTopology W₁.X
    exact isClosed_compl_iff.mpr hopen
  have hC := isClosedMap_stackPointsMap_of_isProper hW₁ hZ w₁
    (isProperMorphismDMStacks_of_isClosedImmersion hW₁ hZ w₁ hw₁) _ hcl
  obtain ⟨S, hS⟩ := exists_closedSubstack_with_point_range hZ _ hC
  have hZ' := chowLocalizationOpenGood Z S hZ
  have hp := chowLocalizationOpenComplementRepresentable Z S
  have hrange := range_openComplement_eq Z S
  obtain ⟨w', hw'⟩ := liftOpenComplement_of_points S w₀ (fun x hx => by
    rw [hS] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    exact hy ⟨x, hinj ((hcomp x).trans hxy.symm)⟩)
  generalize S.openComplement Z = U at hZ' hp hrange w' hw'
  obtain ⟨Z', p⟩ := U
  have hpf := fun T => representableOpenImmersion_fibre_fullyFaithful p.left hp T
  have hjf := fun T => representableOpenImmersion_fibre_fullyFaithful j.left hj T
  let e : (show W₀.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w₀.left) ≅
      (show W₀.X.toSchPseudofunctor ⟶ Z'.X.toSchPseudofunctor from w'.left) ≫
        (show Z'.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from p.left) := eqToIso hw'.symm
  have h1 : ∀ b : Scheme.{u}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} w₁.left p.left j.left w'.left (c ≪≫ e)).app
        ⟨b⟩).toFunctor.IsEquivalence := by
    have hP : ∀ t, stackPointsMap (Pseudofunctor.StrongTrans.id W₁.X.toSchPseudofunctor)
        (stackPointsMap (StackOver.twoFibreProductFst w₁ p).left t) ∈
          Set.range (stackPointsMap j.left) := by
      intro t
      rw [stackPointsMap_id]
      by_contra h
      have h2 : stackPointsMap w₁.left (stackPointsMap (StackOver.twoFibreProductFst w₁ p).left t) =
          stackPointsMap p.left (stackPointsMap (StackOver.twoFibreProductSnd w₁ p).left t) :=
        (congrFun (stackPointsMap_comp_of_iso _ _ _
          (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} w₁.left p.left)) t).trans
            (stackPointsMap_vcomp_apply _ _ t)
      have h3 : stackPointsMap p.left (stackPointsMap (StackOver.twoFibreProductSnd w₁ p).left t) ∈
          Set.range (stackPointsMap p.left) := ⟨_, rfl⟩
      rw [hrange, hS] at h3
      exact h3 ⟨_, h, h2⟩
    obtain ⟨a, ha⟩ := exists_lift_through_open hW₁ (StackOver.twoFibreProductFst w₁ p)
      (Pseudofunctor.StrongTrans.id W₁.X.toSchPseudofunctor) j.left hj hP
    intro b
    refine isEquivalence_lift_app_of_fst _ _ _ _ _ ⟨b⟩ (hjf b.unop).2 (hjf b.unop).1
      (hpf b.unop).2 (hpf b.unop).1 ?_
    rintro x y ⟨i⟩
    exact ⟨(a.app ⟨b⟩).toFunctor.obj ⟨x, y, i⟩,
      nonempty_iso_of_nonempty_cell ha b.unop ⟨x, y, i⟩⟩
  have h2 : ∀ b : Scheme.{u}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} w₀.left p.left
        (𝟙 W₀.X.toSchPseudofunctor) w'.left (λ_ _ ≪≫ e)).app ⟨b⟩).toFunctor.IsEquivalence :=
    fun b => isEquivalence_lift_app_of_fst _ _ _ _ _ ⟨b⟩
      (inferInstanceAs (𝟭 (W₀.X.toSchPseudofunctor.obj ⟨b⟩)).Full)
      (inferInstanceAs (𝟭 (W₀.X.toSchPseudofunctor.obj ⟨b⟩)).Faithful)
      (hpf b.unop).2 (hpf b.unop).1 (fun x y _ => ⟨x, ⟨Iso.refl _⟩⟩)
  exact ⟨Z', hZ', p, w', hp, isClosedImmersion_top_of_isTwoCartesian
    (isTwoCartesian_swap (isTwoCartesian_of_lift_isEquivalence _ _ _ _ (c ≪≫ e) h1)) hw₁, e, h1, h2⟩

end HodgeAtoms.Stack
