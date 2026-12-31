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
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X
local notation "sm(" f ";" X "," Y ")" => (id (α := St[schemeStack X] ⟶ St[schemeStack Y]) (schemeStackMap f))
/-- A common atlas of two étale charts with étale projections to both. -/
theorem bigJFixed_test_refineAtlas {Z : StackInGroupoids.{0}} (hZ : IsDeligneMumford Z)
    {T T₁ : Scheme.{0}} (t : St[schemeStack T] ⟶ St[Z]) (t₁ : St[schemeStack T₁] ⟶ St[Z])
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (ht₁ : IsRepresentableWith (HoldsViaSome @Etale) t₁) :
    ∃ (F : StackInGroupoids.{0}) (f : St[F] ⟶ St[schemeStack T]) (f₁ : St[F] ⟶ St[schemeStack T₁])
      (V : Scheme.{0}) (c : StackInGroupoids.Hom (schemeStack V) F) (d : V ⟶ T) (d₁ : V ⟶ T₁),
      @IsTwoCartesian F (schemeStack T) (schemeStack T₁) Z f f₁ t t₁ ∧ IsRepresentableWith (HoldsViaSome @Etale) c ∧
      IsRepresentableWith (HoldsViaSome @Surjective) c ∧ c.vcomp f = schemeStackMap d ∧
      c.vcomp f₁ = schemeStackMap d₁ ∧ Etale d ∧ Etale d₁ := by
  let F := twoFibreProductStack t t₁
  let f : StackInGroupoids.Hom F (schemeStack T) := TauCeti.Stack.twoFiberProduct.fst.{1, 0} t t₁
  let f₁ : StackInGroupoids.Hom F (schemeStack T₁) :=
    TauCeti.Stack.twoFiberProduct.snd.{1, 0} t t₁
  obtain ⟨V, c, d₁, hcE, hcS, hd₁, hE, -⟩ :=
    exists_fibreProduct_chart t (schemeStack_isDeligneMumford T) hZ t₁ ht₁
  obtain ⟨d, hd, -⟩ := schemeStackHom_representation (c.vcomp f)
  have hdE : Etale d := by
    refine etale_of_isRepresentableWith_etale_schemeStackMap d ?_
    rw [← hd]
    exact hE
  have hsnd : IsRepresentableWith (HoldsViaSome @Etale) f₁ :=
    isRepresentableWith_fst_of_isTwoCartesian (W' := F)
      (isTwoCartesian_swap (stackTwoFibreProductCartesianCell_isTwoCartesian t t₁)) ht
  have hd₁E : Etale d₁ := by
    refine etale_of_isRepresentableWith_etale_schemeStackMap d₁ ?_
    rw [← hd₁]
    exact compositionRepresentableEtale _ _ hcE hsnd
  exact ⟨F,f,f₁,V,c,d,d₁,stackTwoFibreProductCartesianCell_isTwoCartesian t t₁,hcE,hcS,hd,hd₁,hdE,hd₁E⟩
end HodgeAtoms.Stack
