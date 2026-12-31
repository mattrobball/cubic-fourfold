module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernNormalizedDivisor
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.rationalSectionPullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_components_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.wholeIntegralClosedSubstack
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.section_divisor_flat_pullback_equality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_fiber_cycle

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Cycle equality from the local data: given the classification, ramification
indices, coefficients and order formulae from the local computation, together with
the generic lengths, the flat pullback of the pushed normalized section divisor of
`s` is the weighted sum of those of its pullbacks. -/
@[blueprint "section_divisor_flat_pullback_cycle_eq"]
theorem sectionDivisor_flatPullback_cycle_eq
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
    let IW := {D : IntegralClosedSubstack ν.source //
      D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}
    ∀ (NZ : ∀ Z : C, normalizationDatum X Z.1)
      (hd : ∀ Z : C, Z.1.dimension =
        if 0 ≤ k + (n : ℤ) + 1 then ((k + (n : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥)
      (φ : ∀ Z : C, StackOver.Hom (Z.1.W.toStackOver X) (W.W.toStackOver Y))
      (hcomm : ∀ Z : C, Nonempty
        (((show Z.1.W.toStack.toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor from
            (φ Z).left) ≫
          (show W.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (ClosedSubstack.inclusionOver Y W.W).left)) ≅
        ((show Z.1.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
            (ClosedSubstack.inclusionOver X Z.1.W).left) ≫
          (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from g.left))))
      (f : ∀ Z : C, dmFiniteTypeProperStacks.points Z.1.W.toStack →
          dmFiniteTypeProperStacks.points W.W.toStack)
      (hf : ∀ Z : C, @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology Z.1.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) (f Z))
      (hpoints : ∀ (Z : C) (S : Scheme.{u})
        (t : StackInGroupoids.Hom (schemeStack S) Z.1.W.toStack) (x : S),
        f Z (dmFiniteTypeProperStacks.pointOfScheme Z.1.W.toStack S t x) =
          dmFiniteTypeProperStacks.pointOfScheme W.W.toStack S
            (Pseudofunctor.StrongTrans.vcomp t (φ Z).left) x)
      (hdense : ∀ (Z : C) (A : Set (dmFiniteTypeProperStacks.points W.W.toStack)),
        @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology Z.1.W.toStack) ((f Z) ⁻¹' A))
      (sZ : ∀ Z : C,
        let PZ := rationalSectionPullbackTarget (φ Z).left
          (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
          (wholeIntegralClosedSubstack Y W).isDeligneMumford F
        rationalSection Z.1.W.toStack PZ)
      (hsZ : ∀ Z : C, sZ Z ≠ zeroRationalSection Z.1.W.toStack _)
      (coeff : C → ℚ)
      (hlen : ∀ Z : C, HasFlatPullbackLength g W Z.1 (coeff Z))
      (φff : ∀ Z : C, substackFunctionField Y W →+* substackFunctionField X Z.1)
      (img : ∀ Z : C,
        {E : IntegralClosedSubstack (NZ Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} →
        Option IW)
      (ram : ∀ Z : C,
        {E : IntegralClosedSubstack (NZ Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} →
        ℕ)
      (ow : IW → ℤ)
      (oz : ∀ Z : C,
        {E : IntegralClosedSubstack (NZ Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} → ℤ)
      (hPull : ∀ Z : C,
        ∃ fZ : StackOver.Hom (Z.1.W.toStackOver X) (W.W.toStackOver Y),
          Nonempty (Pseudofunctor.StrongTrans.Modification
            (fZ.left.vcomp (ClosedSubstack.inclusionOver Y W.W).left)
            ((ClosedSubstack.inclusionOver X Z.1.W).left.vcomp g.left)) ∧
          SubstackFunctionFieldPullback Y X W Z.1 fZ (φff Z))
      (hVal : ∀ (Z : C)
        (E : {E : IntegralClosedSubstack (NZ Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)}),
        (img Z E = none →
          ∀ u : (substackFunctionField Y W)ˣ,
            divisorialOrder K X Z.1 (k + (n : ℤ)) (hd Z) (NZ Z) E.1
              (by simpa [E.2.2] using E.2.1)
              (Additive.ofMul (Units.map (φff Z).toMonoidHom u)) = 0) ∧
        (∀ D : IW, img Z E = some D →
          ram Z E ≠ 0 ∧
          ∀ u : (substackFunctionField Y W)ˣ,
            divisorialOrder K X Z.1 (k + (n : ℤ)) (hd Z) (NZ Z) E.1
              (by simpa [E.2.2] using E.2.1)
              (Additive.ofMul (Units.map (φff Z).toMonoidHom u)) =
            (ram Z E : ℤ) *
              divisorialOrder K Y W k hW ν D.1
                (by simpa [D.2.2] using D.2.1) (Additive.ofMul u)))
      (hcoeffW : ∀ D : IW,
        firstChernNormalizedDivisor Y W
            (wholeIntegralClosedSubstack Y W).isDeligneMumford F hF s hs ν k D =
          (ow D : ℚ))
      (hcoeffZ : ∀ (Z : C)
        (E : {E : IntegralClosedSubstack (NZ Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)}),
        firstChernNormalizedDivisor X Z.1
            (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
            (let PZ := rationalSectionPullbackTarget (φ Z).left
              (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
              (wholeIntegralClosedSubstack Y W).isDeligneMumford F
            PZ)
            (isInvertible_rationalSectionPullbackTarget (φ Z).left
              (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
              (wholeIntegralClosedSubstack Y W).isDeligneMumford F hF)
            (sZ Z) (hsZ Z) (NZ Z) (k + (n : ℤ)) E =
          (oz Z E : ℚ))
      (hOrd : ∀ (Z : C)
        (E : {E : IntegralClosedSubstack (NZ Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)}),
        (img Z E = none → oz Z E = 0) ∧
        (∀ D : IW, img Z E = some D →
          ram Z E ≠ 0 ∧ oz Z E = (ram Z E : ℤ) * ow D)),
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
  intro C IW NZ hd φ hcomm f hf hpoints hdense sZ hsZ coeff hlen φff img ram ow oz hPull hVal
    hcoeffW hcoeffZ hOrd
  by_cases hk0 : 0 ≤ k
  · have hFib := fun D =>
      flat_pullback_normalized_divisor_fiber_cycle K hX hY g hg n hn k hk0 W hW ν
        NZ coeff hd hlen φff img ram hPull hVal D
    choose hFin hFiber using hFib
    exact sectionDivisor_flatPullback_equality K hX hY g hg n hn k W hW F hF s hs ν
      NZ φ sZ hsZ coeff hd img ram ow oz hcoeffW hcoeffZ hOrd hFin hFiber
  · exact sectionDivisor_flatPullback_equality K hX hY g hg n hn k W hW F hF s hs ν
      NZ φ sZ hsZ coeff hd img ram ow oz hcoeffW hcoeffZ hOrd
      (fun D _ => absurd D.2.2 hk0) (fun D => absurd D.2.2 hk0)

end HodgeAtoms.Stack
