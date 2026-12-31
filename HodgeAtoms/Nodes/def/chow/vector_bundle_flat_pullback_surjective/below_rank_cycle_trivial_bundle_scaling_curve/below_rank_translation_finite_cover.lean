module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.finite_surjective_scheme_cover_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.vanishes_on_normalization_principal_divisor.integral_dm_stack_finite_normal_scheme_cover
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.wholeIntegralClosedSubstack
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Step of `below_rank_translation_witness`: an integral closed substack of the total
space of a trivial bundle has a finite surjective cover by a normal integral scheme. -/
@[blueprint "below_rank_translation_finite_cover"]
theorem belowRankTranslationFiniteCover
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E)
    (htriv : E.carrier ≅
      CategoryTheory.Limits.limit (CategoryTheory.Discrete.functor
        (fun _ : ULift.{u} (Fin r) => _root_.SheafOfModules.unit
          (TauCeti.SheafOfModules.ringCatSheaf
            (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))))) :
    let V : StackOver (Spec (CommRingCat.of K)) := ⟨bundle.total, bundle.proj.vcomp X.toBase⟩
    ∀ (hV : IsDeligneMumford V.X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack V ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack V)
      (m : ℤ) (hm : m < (r : ℤ))
      (W : {W : IntegralSubstack.IntegralClosedSubstack V //
        W.dimension = WithBot.some (Int.toNat m : ℕ∞) ∧ 0 ≤ m}),
      ∃ (N : Over (Spec (CommRingCat.of K)))
        (ι : StackOver.Hom
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map N.hom)))
          (W.1.W.toStackOver V)),
        IsIntegral N.left ∧ IsNormalScheme N.left ∧
          IsFiniteSurjectiveSchemeCoverDMStack (W.1.W.toStackOver V) N ι := by
  intro V hV m hm W
  have hwhole : (wholeIntegralClosedSubstack V W.1).W.objects.prop = ⊤ :=
    ClosedSubstack.top_objects_prop _
  obtain ⟨N, ι, hNint, hNnorm, hcover⟩ :=
    integralDMStack_exists_finiteNormalSchemeCover (W.1.W.toStackOver V)
      (wholeIntegralClosedSubstack V W.1) hwhole
  exact ⟨N, ι, hNint, hNnorm, hcover⟩

end HodgeAtoms.Stack
