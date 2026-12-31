module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_push_coefficient
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reducedImageFactorization
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.proper_morphism_dm_stacks_specializingMap
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_injective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- In the flat base-change setup, the factorisation point map `φ : |Z| → |T|` is
specializing: it is the points map of the proper reduced-image factorisation of
the second projection of the Cartesian square. Step of
`cartesian_generic_fibre_lift_specialization`. -/
@[blueprint "cartesian_generic_fibre_phi_specializing"]
theorem cartesianGenericFibre_phi_specializing {K : Type u} [Field K]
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
    (φ : dmFiniteTypeProperStacks.points Z.1.W.toStack →
      dmFiniteTypeProperStacks.points T.1.W.toStack)
    (hφ : ∀ z, T.1.W.pointsMap (φ z) =
      stackPointsMap (StackOver.twoFibreProductSnd p g).left (Z.1.W.pointsMap z)) :
    @SpecializingMap _ _ (dmFiniteTypeProperStacks.pointsTopology Z.1.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology T.1.W.toStack) φ := by
  obtain ⟨Tval, hTdim⟩ := T
  have himg' : Classical.choose
      (reducedImageFactorization hX' hY' (StackOver.twoFibreProductSnd p g) hp' Z.1) = Tval := himg
  subst himg'
  have hspec := Classical.choose_spec
    (reducedImageFactorization hX' hY' (StackOver.twoFibreProductSnd p g) hp' Z.1)
  obtain ⟨hZ, hT', factor, hproper, ⟨e⟩, -⟩ := hspec
  have hφeq : φ = stackPointsMap factor.left := by
    funext z
    apply ClosedSubstack.pointsMap_injective
      (Classical.choose
        (reducedImageFactorization hX' hY' (StackOver.twoFibreProductSnd p g) hp' Z.1)).W
    have hcompT := stackPointsMap_comp_of_iso factor.left
      ((Classical.choose
        (reducedImageFactorization hX' hY' (StackOver.twoFibreProductSnd p g) hp' Z.1)).W.inclusionOver
          Y').left _ e
    have hcompZ := stackPointsMap_comp_of_iso
      (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left
      (StackOver.twoFibreProductSnd p g).left _ (Iso.refl _)
    have step1 : (Classical.choose
          (reducedImageFactorization hX' hY' (StackOver.twoFibreProductSnd p g) hp' Z.1)).W.pointsMap
          (φ z)
        = stackPointsMap (StackOver.twoFibreProductSnd p g).left (Z.1.W.pointsMap z) := hφ z
    have step2 : stackPointsMap (StackOver.twoFibreProductSnd p g).left (Z.1.W.pointsMap z)
        = stackPointsMap (Pseudofunctor.StrongTrans.vcomp
          (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left
          (StackOver.twoFibreProductSnd p g).left) z := by
      rw [← ClosedSubstack.stackPointsMap_inclusionOver (StackOver.twoFibreProduct p g) Z.1.W]
      exact congrFun hcompZ z
    have step3 : stackPointsMap (Pseudofunctor.StrongTrans.vcomp
          (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left
          (StackOver.twoFibreProductSnd p g).left) z
        = (Classical.choose
          (reducedImageFactorization hX' hY' (StackOver.twoFibreProductSnd p g) hp' Z.1)).W.pointsMap
          (stackPointsMap factor.left z) := by
      rw [← ClosedSubstack.stackPointsMap_inclusionOver Y'
        (Classical.choose
          (reducedImageFactorization hX' hY' (StackOver.twoFibreProductSnd p g) hp' Z.1)).W]
      exact (congrFun hcompT z).symm
    exact step1.trans (step2.trans step3)
  rw [hφeq]
  exact specializingMap_stackPointsMap_of_isProper hZ hT' factor hproper

end HodgeAtoms.Stack
