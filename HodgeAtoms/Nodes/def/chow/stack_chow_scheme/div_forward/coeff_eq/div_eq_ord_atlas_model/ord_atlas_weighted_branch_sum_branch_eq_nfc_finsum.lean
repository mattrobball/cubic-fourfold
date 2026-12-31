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
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.KeyFormulaChart.MinimalPrimeOrder
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme.div_forward.coeff_eq.div_eq_ord_atlas_model.ord_atlas_weighted_branch_sum_branch_eq_nfc_finsum_components
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme.div_forward.coeff_eq.div_eq_ord_atlas_model.ord_atlas_weighted_branch_sum_branch_eq_nfc_finsum_normalization_fibre
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme.div_forward.coeff_eq.div_eq_ord_atlas_model.finsum_eq_fibreDeg_sum
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme.div_forward.coeff_eq.div_eq_ord_atlas_model.nfc_eq_sum_divisorial
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme.div_forward.coeff_eq.div_eq_ord_atlas_model.componentOrd_eq_fibreDeg_sum
import HodgeAtoms.Nodes.«def».chow.chart_refinement_fraction_exists.component_maps
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_divisor_sub_eq_principal_divisor

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- The sum over the minimal primes of the stalk at a codimension-one lift of the
orders of the representing fraction along the branches through those minimal
primes is the normalization fibre coefficient: grouping the minimal primes by the
irreducible components of the reduced support through the lift, applying the finite
birational normalisation formula on each component (read from the normalisation
datum after étale pullback along the chart), identifying the orders on the
normalisation divisors with the divisorial orders of the function-field unit, and
the residue degrees over the lift with the finite point fibre degrees over the
field representative. -/
@[blueprint "def.chow.stack_chow_scheme.div_forward.coeff_eq.div_eq_ord_atlas_model.weighted_branch_sum.branch_order_eq_normalization_fiber_coefficient.finsum_minimal_prime_eq_normalization_fiber_coefficient"]
theorem finsumMinimalPrimeOrd_eq_normalizationFiberCoefficient {K F : Type u} [Field K] [Field F]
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
    [IsNoetherianRing ((reducedClosedSubscheme (ordAtlasSupport ζ p)).presheaf.stalk z)]
    [Ring.KrullDimLE 1 ((reducedClosedSubscheme (ordAtlasSupport ζ p)).presheaf.stalk z)]
    (c d : nonZeroDivisors
      ((reducedClosedSubscheme (ordAtlasSupport ζ p)).presheaf.stalk z))
    (hrep : ordAtlasRepresents p
      ((Units.map a.toMonoidHom f' : (functionField Y.X ζ)ˣ) : functionField Y.X ζ)
      z (c, d)) :
    (∑ᶠ 𝔭 : minimalPrimes ((reducedClosedSubscheme (ordAtlasSupport ζ p)).presheaf.stalk z),
      Stacks.Ring.minimalPrimeOrd 𝔭
        (IsLocalization.mk'
          (Localization (nonZeroDivisors
            ((reducedClosedSubscheme (ordAtlasSupport ζ p)).presheaf.stalk z)))
          (c.val) d)
        (isUnit_of_mul_isUnit_left (y :=
          algebraMap ((reducedClosedSubscheme (ordAtlasSupport ζ p)).presheaf.stalk z)
            (Localization (nonZeroDivisors
              ((reducedClosedSubscheme (ordAtlasSupport ζ p)).presheaf.stalk z)))
            (d.val)) (by
          rw [IsLocalization.mk'_spec]
          exact IsLocalization.map_units _ c))) =
      normalizationFiberCoefficient Y k W hW ν f' r := by
  classical
  haveI : IsLocallyNoetherian (reducedClosedSubscheme (ordAtlasSupport ζ p)) :=
    LocallyOfFiniteType.isLocallyNoetherian (reducedClosedSubschemeι _)
  obtain ⟨v, hv, hC1⟩ := finsumMinimalPrimeOrd_eq_componentOrd
    (V := reducedClosedSubscheme (ordAtlasSupport ζ p)) z hz c d
  obtain ⟨hfinI, φ, hφ, -, -⟩ := chartRefinementComponentMaps
    (V := reducedClosedSubscheme (ordAtlasSupport ζ p)) z
  haveI : Finite {q : Σ y : reducedClosedSubscheme (ordAtlasSupport ζ p),
      cycleComponent (reducedClosedSubscheme (ordAtlasSupport ζ p)) y //
      closure {q.1} ∈ irreducibleComponents (reducedClosedSubscheme (ordAtlasSupport ζ p)) ∧
      cycleComponentι (reducedClosedSubscheme (ordAtlasSupport ζ p)) q.1 q.2 = z} := hfinI
  have hvφ : ∀ i, v i ≠ 0 ∧ φ i c.val = v i * φ i d.val := by
    intro i
    refine ⟨(hv i).1, ?_⟩
    rw [hφ i c.val, hφ i d.val]
    exact (hv i).2
  obtain ⟨T, g, attach, hpack, hform, hfibre⟩ := componentOrd_eq_normalizationFibre Y hY k hk W
    hW U₀ t₀ ht₀ hts₀ ζ hζ a ha ν f' p hp x r hr hη z hzx hz c d hrep φ hφ v hvφ
  have hord0 : ∀ D : {D : IntegralClosedSubstack ν.source //
        D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k},
      D ∉ (principalDivisor K Y k W hW ν f').support →
      divisorialOrder K Y W k hW ν D.1 (by simpa [D.2.2] using D.2.1) (Additive.ofMul f') = 0 := by
    intro D hD
    have h0 : principalDivisor K Y k W hW ν f' D = 0 :=
      Finsupp.notMem_support_iff.mp hD
    rw [coeff_principalDivisor] at h0
    exact_mod_cast h0
  rw [hC1, normalizationFiberCoefficient_eq_sum_divisorialOrder]
  exact componentOrd_eq_sum_fibreDeg_divisorialOrder Y k W hW ν f' r p z v T g attach
    hfinI (fun i => (hpack i).2.2.2.1) hform hfibre hord0

end HodgeAtoms.Stack
