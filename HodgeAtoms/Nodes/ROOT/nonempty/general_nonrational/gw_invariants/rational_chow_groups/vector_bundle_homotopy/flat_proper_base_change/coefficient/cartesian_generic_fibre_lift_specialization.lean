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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.cartesian_generic_fibre_phi_specializing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.cartesian_generic_fibre_specialization_fibre

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- Specialization lifting for the reduced-image factorisation map between the
generic fibres in the Cartesian square `X' = X ×_Y Y'`: a specialization in the
fibre over the reduced image lifts, with first component fixed at the generic
point of `W`, to a specialization in the fibre over `W`. Step of
`cartesian_generic_fibre_dimension_eq`: apply that `φ` is specializing (proper
base change of `p`), then keep the fibre over `ηW` by the reduced-image fibre
uniqueness over `ηV`. -/
@[blueprint "cartesian_generic_fibre_lift_specialization"]
theorem cartesianGenericFibre_lift_specialization {K : Type u} [Field K]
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
    (z : dmFiniteTypeProperStacks.points Z.1.W.toStack)
    (hz : stackPointsMap g'.left (Z.1.W.pointsMap z) = W.1.W.pointsMap ηW)
    (t' : dmFiniteTypeProperStacks.points T.1.W.toStack)
    (ht' : stackPointsMap g.left (T.1.W.pointsMap t') =
      (Classical.choose (reducedImageFactorization hX hY p hp W.1)).W.pointsMap ηV)
    (hspec : @Specializes _ (dmFiniteTypeProperStacks.pointsTopology T.1.W.toStack)
      (φ z) t') :
    ∃ z' : dmFiniteTypeProperStacks.points Z.1.W.toStack,
      @Specializes _ (dmFiniteTypeProperStacks.pointsTopology Z.1.W.toStack) z z' ∧
        φ z' = t' ∧
        stackPointsMap g'.left (Z.1.W.pointsMap z') = W.1.W.pointsMap ηW := by
  classical
  let : TopologicalSpace (dmFiniteTypeProperStacks.points Z.1.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology Z.1.W.toStack
  let : TopologicalSpace (dmFiniteTypeProperStacks.points T.1.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology T.1.W.toStack
  -- `φ` is specializing (proper base change of `p` / reduced-image factorisation).
  have hφspec : SpecializingMap φ :=
    cartesianGenericFibre_phi_specializing hX hY hY' p hp g hg g' hg'proj hg' hX' hp'
      k l W hV T hT Z himg φ hφ
  obtain ⟨z', hz'spec, hz'φ⟩ := hφspec hspec
  refine ⟨z', hz'spec, hz'φ, ?_⟩
  exact cartesianGenericFibre_specialization_fibre hX hY p hp g g' hg'proj W.1
    (hV.trans W.2.1.symm) Z.2 ηW hηW ηV hηV eWV φ hφ z z' hz hz'spec t' hz'φ ht'

end HodgeAtoms.Stack
