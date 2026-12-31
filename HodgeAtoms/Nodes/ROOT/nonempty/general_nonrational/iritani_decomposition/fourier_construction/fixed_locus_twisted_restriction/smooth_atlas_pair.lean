module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_affineLift
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.Concepts.etale_chart_cube
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.uniqueness_aux.cover
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.regular_flat
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.dm_of_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.smooth_cotangent_tor
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X
local notation "sm(" f ";" X "," Y ")" => (id (α := St[schemeStack X] ⟶ St[schemeStack Y]) (schemeStackMap f))

/-- The fibre product of two representable smooth charts admits an étale atlas smooth over both charts. -/
theorem bigJFixed_smooth_atlas_pair {Z : StackInGroupoids.{0}} (_hZ : IsAlgebraicStack Z)
    {T T₁ : Scheme.{0}} (t : St[schemeStack T] ⟶ St[Z]) (t₁ : St[schemeStack T₁] ⟶ St[Z])
    (ht : IsRepresentableWith (HoldsViaSome @Smooth) t)
    (ht₁ : IsRepresentableWith (HoldsViaSome @Smooth) t₁) :
    ∃ (F : StackInGroupoids.{0}) (f : St[F] ⟶ St[schemeStack T]) (f₁ : St[F] ⟶ St[schemeStack T₁])
      (V : Scheme.{0}) (c : StackInGroupoids.Hom (schemeStack V) F) (d : V ⟶ T) (d₁ : V ⟶ T₁),
      @IsTwoCartesian F (schemeStack T) (schemeStack T₁) Z f f₁ t t₁ ∧ IsRepresentableWith (HoldsViaSome @Etale) c ∧
      IsRepresentableWith (HoldsViaSome @Surjective) c ∧ c.vcomp f = schemeStackMap d ∧
      c.vcomp f₁ = schemeStackMap d₁ ∧ Smooth d ∧ Smooth d₁ := by
  let F := twoFibreProductStack t t₁
  let f : StackInGroupoids.Hom F (schemeStack T) := TauCeti.Stack.twoFiberProduct.fst.{1, 0} t t₁
  let f₁ : StackInGroupoids.Hom F (schemeStack T₁) :=
    TauCeti.Stack.twoFiberProduct.snd.{1, 0} t t₁
  have hfst : IsRepresentableWith (HoldsViaSome @Smooth) f :=
    isRepresentableWith_fst_of_isTwoCartesian (W' := F)
      (stackTwoFibreProductCartesianCell_isTwoCartesian t t₁) ht₁
  have rep : IsRepresentableWith (fun _ _ _ => True) f := by
    refine ⟨hfst.1,hfst.2.1,?_⟩
    intro U p
    obtain ⟨R,-⟩ := hfst.2.2 U p
    exact ⟨R,trivial⟩
  have hF := isDeligneMumford_of_representable f rep (schemeStack_isDeligneMumford T)
  obtain ⟨V,c,hcE,hcS⟩ := hF.exists_etale_atlas
  obtain ⟨d₁,hd₁,-⟩ := schemeStackHom_representation (c.vcomp f₁)
  have hE := compositionRepresentableSmooth _ _ (isRepresentableWith_smooth_of_etale hcE) hfst
  obtain ⟨d, hd, -⟩ := schemeStackHom_representation (c.vcomp f)
  have hdE : Smooth d := by
    refine smooth_of_isRepresentableWith_schemeStackMap d ?_
    rw [← hd]
    exact hE
  have hsnd : IsRepresentableWith (HoldsViaSome @Smooth) f₁ :=
    isRepresentableWith_fst_of_isTwoCartesian (W' := F)
      (isTwoCartesian_swap (stackTwoFibreProductCartesianCell_isTwoCartesian t t₁)) ht
  have hd₁E : Smooth d₁ := by
    refine smooth_of_isRepresentableWith_schemeStackMap d₁ ?_
    rw [← hd₁]
    exact compositionRepresentableSmooth _ _ (isRepresentableWith_smooth_of_etale hcE) hsnd
  exact ⟨F,f,f₁,V,c,d,d₁,stackTwoFibreProductCartesianCell_isTwoCartesian t t₁,hcE,hcS,hd,hd₁,hdE,hd₁E⟩
end HodgeAtoms.Stack
