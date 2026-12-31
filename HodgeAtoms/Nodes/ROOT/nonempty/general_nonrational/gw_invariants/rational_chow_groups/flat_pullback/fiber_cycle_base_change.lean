module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.open_immersion_pushforward_base_change_generator_canonical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.two_fibre_product_fst_flat_pure_dim
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.two_fibre_product_snd_is_proper
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.two_fibre_product_dm_finite_type

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Flat-proper base change for one divisor `D` on the normalization source: with
`X' = source(ν) ×_Y X`, the flat pullback along `f` of the pushforward of `[D]` to `Y`
equals the pushforward along the second projection of the flat pullback of `[D]` along
the first projection. -/
@[blueprint "flat_pullback_normalized_divisor_fiber_cycle_base_change"]
theorem flat_pullback_normalized_divisor_fiber_cycle_base_change
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) (hk : 0 ≤ k) (W : IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum Y W) :
    let IW := {D : IntegralClosedSubstack ν.source //
      D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}
    ∀ (D : IW),
      ∃ (hQ : IsDeligneMumford
          (StackOver.twoFibreProduct
            (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
            f).X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack
          (StackOver.twoFibreProduct
            (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
            f) ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack
          (StackOver.twoFibreProduct
            (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
            f))
        (hp' : IsProperMorphismDMStacks hQ hX
          (StackOver.twoFibreProductSnd
            (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
            f))
        (hf' : IsFlatMorphismDMStacks
          (StackOver.twoFibreProductFst
            (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
            f).left)
        (hn' : IsPureRelativeDimensionDMStacks
          (StackOver.twoFibreProductFst
            (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
            f).left n),
        (flatPullbackCycleMap hX hY f hf n hn
          (flat_pullback_dimension_over_field K hX hY f hf n hn) k)
          (cyclePushforward
            ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
              ν.sourceWhole.isFiniteType⟩ hY
            (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
            (normalization_pushforward_proper Y W ν)
            k (Finsupp.single D 1)) =
          cyclePushforward hQ hX
            (StackOver.twoFibreProductSnd
              (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
              f) hp' (k + (n : ℤ))
            ((flatPullbackCycleMap hQ
              ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
                ν.sourceWhole.isFiniteType⟩
              (StackOver.twoFibreProductFst
                (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
                f) hf' n hn'
              (flat_pullback_dimension_over_field K hQ
                ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
                  ν.sourceWhole.isFiniteType⟩
                (StackOver.twoFibreProductFst
                  (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
                  f) hf' n hn') k) (Finsupp.single D 1)) := by
  classical
  intro IW D
  have hSource : IsDeligneMumford ν.source.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack ν.source ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack ν.source :=
    ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
      ν.sourceWhole.isFiniteType⟩
  have hQ : IsDeligneMumford
        (StackOver.twoFibreProduct
          (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
          f).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        (StackOver.twoFibreProduct
          (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
          f) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        (StackOver.twoFibreProduct
          (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
          f) :=
    twoFibreProduct_dmFiniteType hX hY hSource f
      (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
  have hp' : IsProperMorphismDMStacks hQ hX
      (StackOver.twoFibreProductSnd
        (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
        f) :=
    twoFibreProductSnd_isProper_of_isTwoCartesian hY hX hSource f
      (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
      hQ (normalization_pushforward_proper Y W ν)
  have hf' : IsFlatMorphismDMStacks
      (StackOver.twoFibreProductFst
        (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
        f).left :=
    (twoFibreProductFst_flat_pureDimension_of_isTwoCartesian hY hX hSource f
      (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
      hf n hn).1
  have hn' : IsPureRelativeDimensionDMStacks
      (StackOver.twoFibreProductFst
        (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
        f).left n :=
    (twoFibreProductFst_flat_pureDimension_of_isTwoCartesian hY hX hSource f
      (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
      hf n hn).2
  refine ⟨hQ, hp', hf', hn', ?_⟩
  exact openImmersionPushforwardBaseChange_generatorCanonical hSource hY hX
    (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
    (normalization_pushforward_proper Y W ν) f hf n hn hf' hn' hQ hp' k D

end HodgeAtoms.Stack
