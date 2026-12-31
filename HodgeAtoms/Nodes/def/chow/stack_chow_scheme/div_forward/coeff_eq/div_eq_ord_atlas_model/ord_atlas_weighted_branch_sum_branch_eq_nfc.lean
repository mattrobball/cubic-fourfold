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
public import HodgeAtoms.Nodes.«def».chow.stack_normalization_fiber_coefficient
public import HodgeAtoms.Nodes.«def».chow.branch_order
public import HodgeAtoms.Nodes.«def».chow.stack_ord_atlas_public.ordAtlasRepresents
import HodgeAtoms.Nodes.«def».chow.branch_order_finsum_minimal_prime
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme.div_forward.coeff_eq.div_eq_ord_atlas_model.ord_atlas_weighted_branch_sum_branch_eq_nfc_finsum

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- At a codimension-one lift to the reduced support on an étale chart, the branch
order of a representing pair for the canonical image of `f'` is the normalization
fibre coefficient of `f'` over a field representative of the chart point: the
normalization of the stalk is read from the normalization datum, its branches lie
on the divisors of the principal divisor, the branch orders are the divisorial
orders, and the residue-degree-weighted branch sum on each divisor is the degree
of its finite fibre over the representative. -/
@[blueprint "def.chow.stack_chow_scheme.div_forward.coeff_eq.div_eq_ord_atlas_model.weighted_branch_sum.branch_order_eq_normalization_fiber_coefficient"]
theorem branchOrder_eq_normalizationFiberCoefficient {K F : Type u} [Field K] [Field F]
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
      (StackPoints.ofScheme p x) = m ∧ (m : ℤ) = k)
    (z : reducedClosedSubscheme (ordAtlasSupport ζ p))
    (hzx : reducedClosedSubschemeι (ordAtlasSupport ζ p) z = x)
    (hz : Order.coheight z = 1)
    (c d : nonZeroDivisors
      ((reducedClosedSubscheme (ordAtlasSupport ζ p)).presheaf.stalk z))
    (hrep : ordAtlasRepresents p
      ((Units.map a.toMonoidHom f' : (functionField Y.X ζ)ˣ) : functionField Y.X ζ)
      z (c, d)) :
    (branchOrder ((reducedClosedSubscheme (ordAtlasSupport ζ p)).presheaf.stalk z) c d : ℚ) =
      (normalizationFiberCoefficient Y k W hW ν f' r : ℚ) := by
  classical
  have hdim : ringKrullDim
      ((reducedClosedSubscheme (ordAtlasSupport ζ p)).presheaf.stalk z) = 1 := by
    simp [ringKrullDim_stalk_eq_coheight, hz]
  haveI : IsLocallyNoetherian (reducedClosedSubscheme (ordAtlasSupport ζ p)) :=
    LocallyOfFiniteType.isLocallyNoetherian (reducedClosedSubschemeι _)
  haveI : IsNoetherianRing
      ((reducedClosedSubscheme (ordAtlasSupport ζ p)).presheaf.stalk z) := inferInstance
  haveI : Ring.KrullDimLE 1
      ((reducedClosedSubscheme (ordAtlasSupport ζ p)).presheaf.stalk z) := by
    rw [Ring.krullDimLE_iff]
    exact le_of_eq hdim
  haveI : IsReduced
      ((reducedClosedSubscheme (ordAtlasSupport ζ p)).presheaf.stalk z) := inferInstance
  rw [branchOrder_eq_finsum_minimalPrimeOrd _ hdim c d]
  exact_mod_cast finsumMinimalPrimeOrd_eq_normalizationFiberCoefficient Y hY k hk W hW
    U₀ t₀ ht₀ hts₀ ζ hζ a ha ν f' p hp x r hr hη z hzx hz c d hrep

end HodgeAtoms.Stack
