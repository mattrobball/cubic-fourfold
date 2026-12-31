module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_div
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_function_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_principal_divisor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.substackFunctionField
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.def.stack_layer.deligne_mumford_stack
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme.div_forward.coeff_eq.div_eq_ord_atlas_model.ord_atlas_weighted_branch_sum_lift
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme.div_forward.coeff_eq.div_eq_ord_atlas_model.ord_atlas_weighted_branch_sum_branch_eq_nfc
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme.div_forward.coeff_eq.div_eq_ord_atlas_model.ord_atlas_weighted_branch_sum_weighted_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_nfc_eq_weighted

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- At a point of height `k` on an étale chart of a separated finite-type
Deligne-Mumford stack over a field, with an integral closed substack `W` of
dimension `k + 1` and a normalization of `W`, the chart order is the weighted
sum over the principal divisor on the normalization, the weights being the
degrees of the full fibres over a field representative of the point. The
function-field comparison `a` is not arbitrary: `ha` pins it to the canonical
evaluation-compatible comparison of `stack_coarse_generic_function_field`
(the chosen unique isomorphism compatible with evaluation on the generic
residual gerbe). -/
@[blueprint "def.chow.stack_chow_scheme.div_forward.coeff_eq.div_eq_ord_atlas_model.weighted_branch_sum"]
theorem model_ordAtlas_eq_weightedBranchSum {K F : Type u} [Field K] [Field F]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (k : ℤ) (hk : 0 ≤ k) (W : IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (U₀ : Scheme.{u}) (t₀ : StackInGroupoids.Hom (schemeStack U₀) W.W.toStack)
    (ht₀ : IsRepresentableWith (HoldsViaSome @Etale) t₀)
    (hts₀ : IsRepresentableWith (HoldsViaSome @Surjective) t₀)
    (ζ : StackPoints Y.X)
    (hζ : closure {ζ} = Set.range (StackPoints.ofScheme
      (t₀.vcomp (ClosedSubstack.inclusionOver Y W.W).left)))
    (a : substackFunctionField Y W ≃+* functionField Y.X ζ)
    (ha : a = (coarseGenericFunctionField Y W ζ ⟨U₀, t₀, ht₀, hts₀, hζ⟩).exists.choose)
    (ν : normalizationDatum Y W) (f' : (substackFunctionField Y W)ˣ)
    {U : Scheme.{u}} [IsLocallyNoetherian U]
    (p : StackInGroupoids.Hom (schemeStack U) Y.X)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p)
    (x : U)
    (r : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) Y.X)
    (hr : StackPoints.ofScheme r (IsLocalRing.closedPoint F) =
      StackPoints.ofScheme p x)
    (hη : ∃ m : ℕ, @height _ (specializationPreorder (StackPoints Y.X))
      (StackPoints.ofScheme p x) = m ∧ (m : ℤ) = k) :
    (ordAtlas p x
        ((Units.map a.toMonoidHom f' : (functionField Y.X ζ)ˣ) : functionField Y.X ζ) : ℚ) =
      let pS : ν.source.toOver ⟶ Y.toOver := ν.nu ≫ ClosedSubstack.inclusionOver Y W.W
      let z := principalDivisor K Y k W hW ν f'
      ∑ D ∈ z.support, (finitePointFiberDegree
        ((ClosedSubstack.inclusionOver ν.source D.1.W).left.vcomp pS.left) r : ℚ) * z D := by
  classical
  have hcases := ordAtlas_eq_zero_or_branchOrder p x (Units.map a.toMonoidHom f')
  rcases hcases with h0 | h1
  · have hord0 := h0.1
    have hno := h0.2
    have hsum := weightedBranchSum_eq_zero_of_no_lift Y hY k hk W hW U₀ t₀ ht₀ hts₀ ζ hζ
      a ha ν f' p hp x r hr hη hno
    rw [hord0]
    exact_mod_cast hsum.symm
  · obtain ⟨z, c, d, hrest⟩ := h1
    have hzx := hrest.1
    have hz := hrest.2.1
    have hrep := hrest.2.2.1
    have hord := hrest.2.2.2
    have hbranch := branchOrder_eq_normalizationFiberCoefficient Y hY k hk W hW U₀ t₀ ht₀
      hts₀ ζ hζ a ha ν f' p hp x r hr hη z hzx hz c d hrep
    have hnfc := stack_div_nfc_eq_weighted Y k hk W hW ν f' r
    rw [hord]
    exact hbranch.trans hnfc

end HodgeAtoms.Stack
