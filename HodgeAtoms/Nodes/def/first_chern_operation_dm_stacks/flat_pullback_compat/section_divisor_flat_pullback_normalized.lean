module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernNormalizedDivisor
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.rationalSectionPullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_components_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.wholeIntegralClosedSubstack
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.section_divisor_flat_pullback_choices
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.section_divisor_flat_pullback_morphism
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.section_divisor_flat_pullback_local_orders
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.section_divisor_flat_pullback_cycle_eq

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Flat pullback of a pushed normalized section divisor: the flat pullback of the
degree-`k` cycle obtained from a nonzero rational section `s` of an invertible sheaf
`F` on `W` (normalize, take the section divisor, push to `Y`) decomposes as the sum
over the reduced inverse-image components `Z` of `W`, weighted by the generic flat
pullback lengths, of the pushed normalized section divisors of the pulled-back
sections on `Z`. Integrality of `W` forces `-1 ≤ k`. -/
@[blueprint "section_divisor_flat_pullback_normalized"]
theorem sectionDivisor_flatPullback_normalized
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (g : StackOver.Hom X Y) (hg : IsFlatMorphismDMStacks g.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks g.left n)
    (k : ℤ) (W : IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (F : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor))
    (hF : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf W.W.toStack.toSchPseudofunctor) F)
    (s : rationalSection W.W.toStack F)
    (hs : s ≠ zeroRationalSection W.W.toStack F)
    (ν : normalizationDatum Y W) :
    let C := {Z : IntegralClosedSubstack X // IsInverseImageComponent g W Z}
    letI : Finite C := inverse_image_components_finite hX hY g hg W
    letI : Fintype C := Fintype.ofFinite C
    ∃ (φ : ∀ Z : C, StackOver.Hom (Z.1.W.toStackOver X) (W.W.toStackOver Y))
      (hcomm : ∀ Z : C, Nonempty
        (((show Z.1.W.toStack.toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor from
            (φ Z).left) ≫
          (show W.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (ClosedSubstack.inclusionOver Y W.W).left)) ≅
        ((show Z.1.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
            (ClosedSubstack.inclusionOver X Z.1.W).left) ≫
          (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from g.left))))
      (NZ : ∀ Z : C, normalizationDatum X Z.1)
      (sZ : ∀ Z : C,
        let PZ := rationalSectionPullbackTarget (φ Z).left
          (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
          (wholeIntegralClosedSubstack Y W).isDeligneMumford F
        rationalSection Z.1.W.toStack PZ)
      (hsZ : ∀ Z : C, sZ Z ≠ zeroRationalSection Z.1.W.toStack _)
      (coeff : C → ℚ)
      (hd : ∀ Z : C, Z.1.dimension =
        if 0 ≤ k + (n : ℤ) + 1 then ((k + (n : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥),
      -1 ≤ k ∧
      (∀ Z : C,
        ∃ (f : dmFiniteTypeProperStacks.points Z.1.W.toStack →
            dmFiniteTypeProperStacks.points W.W.toStack)
          (hf : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology Z.1.W.toStack)
            (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) f)
          (hpoints : ∀ (S : Scheme.{u})
            (t : StackInGroupoids.Hom (schemeStack S) Z.1.W.toStack) (x : S),
            f (dmFiniteTypeProperStacks.pointOfScheme Z.1.W.toStack S t x) =
              dmFiniteTypeProperStacks.pointOfScheme W.W.toStack S
                (Pseudofunctor.StrongTrans.vcomp t (φ Z).left) x)
          (hdense : ∀ A : Set (dmFiniteTypeProperStacks.points W.W.toStack),
            @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
            @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
            @Dense _ (dmFiniteTypeProperStacks.pointsTopology Z.1.W.toStack) (f ⁻¹' A)),
          sZ Z = rationalSectionPullback (φ Z).left
            (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
            (wholeIntegralClosedSubstack Y W).isDeligneMumford F f hf hpoints hdense s) ∧
      (∀ Z, HasFlatPullbackLength g W Z.1 (coeff Z)) ∧
      (flatPullbackCycleMap hX hY g hg n hn
        (flat_pullback_dimension_over_field K hX hY g hg n hn) k)
        (cyclePushforward
          ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
            ν.sourceWhole.isFiniteType⟩ hY
          (show ν.source.toOver ⟶ Y.toOver from
            ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
          (normalization_pushforward_proper Y W ν)
          k (firstChernNormalizedDivisor Y W
            (wholeIntegralClosedSubstack Y W).isDeligneMumford F hF s hs ν k)) =
        ∑ Z : C, coeff Z • cyclePushforward
          ⟨(NZ Z).sourceWhole.isDeligneMumford, (NZ Z).sourceWhole.isSeparated,
            (NZ Z).sourceWhole.isFiniteType⟩ hX
          (show (NZ Z).source.toOver ⟶ X.toOver from
            (NZ Z).nu ≫ ClosedSubstack.inclusionOver X Z.1.W)
          (normalization_pushforward_proper X Z.1 (NZ Z))
          (k + (n : ℤ)) (firstChernNormalizedDivisor X Z.1
            (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
            (let PZ := rationalSectionPullbackTarget (φ Z).left
              (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
              (wholeIntegralClosedSubstack Y W).isDeligneMumford F
            PZ)
            (isInvertible_rationalSectionPullbackTarget (φ Z).left
              (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
              (wholeIntegralClosedSubstack Y W).isDeligneMumford F hF)
            (sZ Z) (hsZ Z) (NZ Z) (k + (n : ℤ))) := by
  classical
  obtain ⟨NZ, coeff, hd, hk, hlen⟩ :=
    sectionDivisor_flatPullback_choices K hX hY g hg n hn k W hW
  have hmorph := fun (Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent g W Z}) =>
    sectionDivisor_flatPullback_morphism K hX hY g hg W F s hs Z.1 Z.2
  choose φ hcomm f hf hpoints hdense hsZpull using hmorph
  let sZ : ∀ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent g W Z},
      let PZ := rationalSectionPullbackTarget (φ Z).left
        (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
        (wholeIntegralClosedSubstack Y W).isDeligneMumford F
      rationalSection Z.1.W.toStack PZ := fun Z =>
    rationalSectionPullback (φ Z).left
      (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
      (wholeIntegralClosedSubstack Y W).isDeligneMumford F (f Z) (hf Z) (hpoints Z)
      (hdense Z) s
  obtain ⟨φff, img, ram, ow, oz, hPull, hVal, hcoeffW, hcoeffZ, hOrd⟩ :=
    sectionDivisor_flatPullback_localOrders K hX hY g hg n hn k hk W hW F hF s hs ν
      NZ hd φ hcomm f hf hpoints hdense sZ hsZpull (fun Z => rfl)
  refine ⟨φ, hcomm, NZ, sZ, hsZpull, coeff, hd, hk, ?_, hlen, ?_⟩
  · intro Z
    exact ⟨f Z, hf Z, hpoints Z, hdense Z, rfl⟩
  · exact sectionDivisor_flatPullback_cycle_eq K hX hY g hg n hn k W hW F hF s hs ν
      NZ hd φ hcomm f hf hpoints hdense sZ hsZpull coeff hlen φff img ram ow oz hPull hVal
      hcoeffW hcoeffZ hOrd

end HodgeAtoms.Stack
