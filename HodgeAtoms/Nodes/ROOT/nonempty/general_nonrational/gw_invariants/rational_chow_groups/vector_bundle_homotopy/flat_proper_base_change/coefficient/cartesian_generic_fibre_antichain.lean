module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_push_coefficient
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reducedImageFactorization
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import Mathlib.AlgebraicGeometry.Fiber
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.cartesian_generic_fibre_antichain_chart_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.cartesian_generic_fibre_antichain_chart_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_injective

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- Antichain property for the reduced-image factorisation map between the
generic fibres in the Cartesian square `X' = X ×_Y Y'`: the map identifies no
two distinct comparable points of the fibre over `W`. Step of
`cartesian_generic_fibre_dimension_eq`: in a compatible étale chart the two
points have the same chart projections over the generic points of `W` and of
the reduced image, and a proper generization there would give a nontrivial
specialization in the fibre product of the chart residue fields, which is
zero-dimensional. -/
@[blueprint "cartesian_generic_fibre_antichain"]
theorem cartesianGenericFibre_antichain {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (g : StackOver.Hom Y' Y) (hg : IsFlatMorphismDMStacks g.left)
    (g' : StackOver.Hom (StackOver.twoFibreProduct p g) X)
    (hg'proj : g'.left = TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left)
    (hg' : IsFlatMorphismDMStacks g'.left)
    (hX' : IsDeligneMumford (StackOver.twoFibreProduct p g).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.twoFibreProduct p g) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.twoFibreProduct p g))
    (hp' : IsProperMorphismDMStacks hX' hY' (StackOver.twoFibreProductSnd p g))
    (k l : ℤ)
    (W : {W : IntegralClosedSubstack X //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
    (hV : (Classical.choose (reducedImageFactorization hX hY p hp W.1)).dimension =
      WithBot.some (Int.toNat k : ℕ∞))
    (T : {T : IntegralClosedSubstack Y' //
      T.dimension = WithBot.some (Int.toNat l : ℕ∞) ∧ 0 ≤ l})
    (hT : IsInverseImageComponent g
      (Classical.choose (reducedImageFactorization hX hY p hp W.1)) T.1)
    (Z : {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
      IsInverseImageComponent g' W.1 Z})
    (himg : Classical.choose (reducedImageFactorization hX' hY'
        (StackOver.twoFibreProductSnd p g) hp' Z.1) = T.1)
    (ηZ : dmFiniteTypeProperStacks.points Z.1.W.toStack)
    (ηW : dmFiniteTypeProperStacks.points W.1.W.toStack)
    (ηT : dmFiniteTypeProperStacks.points T.1.W.toStack)
    (ηV : dmFiniteTypeProperStacks.points
      (Classical.choose (reducedImageFactorization hX hY p hp W.1)).W.toStack)
    (hηZ : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Z.1.W.toStack)
      ηZ Set.univ)
    (hηW : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology W.1.W.toStack)
      ηW Set.univ)
    (hηT : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology T.1.W.toStack)
      ηT Set.univ)
    (hηV : @IsGenericPoint _
      (dmFiniteTypeProperStacks.pointsTopology
        (Classical.choose (reducedImageFactorization hX hY p hp W.1)).W.toStack)
      ηV Set.univ)
    (eZW : stackPointsMap g'.left (Z.1.W.pointsMap ηZ) = W.1.W.pointsMap ηW)
    (eZT : stackPointsMap (StackOver.twoFibreProductSnd p g).left (Z.1.W.pointsMap ηZ) =
      T.1.W.pointsMap ηT)
    (eWV : stackPointsMap p.left (W.1.W.pointsMap ηW) =
      (Classical.choose (reducedImageFactorization hX hY p hp W.1)).W.pointsMap ηV)
    (eTV : stackPointsMap g.left (T.1.W.pointsMap ηT) =
      (Classical.choose (reducedImageFactorization hX hY p hp W.1)).W.pointsMap ηV)
    (φ : dmFiniteTypeProperStacks.points Z.1.W.toStack →
      dmFiniteTypeProperStacks.points T.1.W.toStack)
    (hφ : ∀ z, T.1.W.pointsMap (φ z) =
      stackPointsMap (StackOver.twoFibreProductSnd p g).left (Z.1.W.pointsMap z))
    (z z' : dmFiniteTypeProperStacks.points Z.1.W.toStack)
    (hz : stackPointsMap g'.left (Z.1.W.pointsMap z) = W.1.W.pointsMap ηW)
    (hz' : stackPointsMap g'.left (Z.1.W.pointsMap z') = W.1.W.pointsMap ηW)
    (hgen : @Specializes _ (dmFiniteTypeProperStacks.pointsTopology Z.1.W.toStack)
      z' z)
    (hφeq : φ z' = φ z) :
    z' = z := by
  obtain ⟨UW, UT, C, aW, aT, rC, _rWT, fW, fT, pT, pC, c, c', _haW, _haT, _haWT, hspC, hc, hc',
    _hWc, _hWc', _hTc, _hTc', _hfW, hfT, hpC, hfin, halg, halg'⟩ :=
    cartesianGenericFibreAntichain_chartLift
      hX hY hY' p hp g hg g' hg'proj hg' hX' hp' k l W hV T hT Z himg ηZ ηW ηT ηV
      hηZ hηW hηT hηV eZW eZT eWV eTV φ hφ z z' hz hz' hgen hφeq
  have hcc : c' = c :=
    cartesianGenericFibreAntichain_chartEq fT pT pC hpC hfin c c' hspC hfT halg halg'
  exact Z.1.W.pointsMap_injective (by rw [← hc', ← hc, hcc])

end HodgeAtoms.Stack
