module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_principal_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_choices
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_local_orders
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_fiber_cycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_equality
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback.api
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.NumberTheory.NumberField.Basic
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import TauCeti.RingTheory.Nagata

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The pullback of a pushed normalized principal divisor decomposes as the weighted sum
of pushed normalized principal divisors on the reduced inverse-image components. -/
@[blueprint "dm_stack_flat_pullback_normalized_divisor"]
theorem flat_pullback_normalized_divisor
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) (hk : 0 ≤ k) (W : IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum Y W) (r : (substackFunctionField Y W)ˣ) :
    let C := {Z : IntegralClosedSubstack X // IsInverseImageComponent f W Z}
    letI : Finite C := inverse_image_components_finite hX hY f hf W
    letI : Fintype C := Fintype.ofFinite C
    ∃ (N : ∀ Z : C, normalizationDatum X Z.1)
      (s : ∀ Z : C, (substackFunctionField X Z.1)ˣ)
      (m : C → ℚ)
      (hd : ∀ Z : C, Z.1.dimension =
        if 0 ≤ k + (n : ℤ) + 1 then ((k + (n : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥),
      (∀ Z, HasFlatPullbackLength f W Z.1 (m Z)) ∧
      (flatPullbackCycleMap hX hY f hf n hn (flat_pullback_dimension_over_field K hX hY f hf n hn) k)
        (cyclePushforward
      ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated, ν.sourceWhole.isFiniteType⟩ hY
      (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
      (normalization_pushforward_proper Y W ν)
      k (principalDivisor K Y k W hW ν r)) =
        ∑ Z : C, m Z • cyclePushforward
          ⟨(N Z).sourceWhole.isDeligneMumford, (N Z).sourceWhole.isSeparated,
            (N Z).sourceWhole.isFiniteType⟩ hX
          (show (N Z).source.toOver ⟶ X.toOver from
            (N Z).nu ≫ ClosedSubstack.inclusionOver X Z.1.W)
          (normalization_pushforward_proper X Z.1 (N Z))
          (k + (n : ℤ)) (principalDivisor K X (k + (n : ℤ)) Z.1 (hd Z) (N Z) (s Z)) := by
  classical
  obtain ⟨N, m, hd, hlen⟩ :=
    flat_pullback_normalized_divisor_choices K hX hY f hf n hn k hk W hW
  have hLoc := fun (Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent f W Z}) =>
    flat_pullback_normalized_divisor_local_orders K hX hY f hf n hn k hk W hW ν Z.1 Z.2 (N Z) (hd Z)
  choose φ img ram hPull hVal using hLoc
  have hPull' : ∀ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent f W Z},
      ∃ fZ : StackOver.Hom (Z.1.W.toStackOver X) (W.W.toStackOver Y),
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (fZ.left.vcomp (ClosedSubstack.inclusionOver Y W.W).left)
          ((ClosedSubstack.inclusionOver X Z.1.W).left.vcomp f.left)) ∧
        SubstackFunctionFieldPullback Y X W Z.1 fZ (φ Z) := by
    intro Z
    rcases hPull Z with ⟨fZ, c, U, i, j, hModOver, hModCoarse, hChart, hOpen, hDense, hInt,
      hDomI, hDomJ, hEq⟩
    exact ⟨fZ, hModOver, (substackFunctionFieldPullback_def Y X W Z.1 fZ (φ Z)).2
      ⟨c, U, i, j, hModCoarse, hChart, hOpen, hDense, hInt, hDomI, hDomJ, hEq⟩⟩
  have hFib := fun (D : {D : IntegralClosedSubstack ν.source //
      D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}) =>
    flat_pullback_normalized_divisor_fiber_cycle K hX hY f hf n hn k hk W hW ν
      N m hd hlen φ img ram hPull' hVal D
  choose hFin hFiber using hFib
  let s : ∀ (Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent f W Z}),
      (substackFunctionField X Z.1)ˣ :=
    fun Z => Units.map (φ Z).toMonoidHom r
  have hOrd : ∀ (Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent f W Z})
      (E : {E : IntegralClosedSubstack (N Z).source //
        E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)}),
      (img Z E = none →
        divisorialOrder K X Z.1 (k + (n : ℤ)) (hd Z) (N Z) E.1
          (by simpa [E.2.2] using E.2.1) (Additive.ofMul (s Z)) = 0) ∧
      (∀ D : {D : IntegralClosedSubstack ν.source //
          D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k},
        img Z E = some D →
        ram Z E ≠ 0 ∧
        divisorialOrder K X Z.1 (k + (n : ℤ)) (hd Z) (N Z) E.1
          (by simpa [E.2.2] using E.2.1) (Additive.ofMul (s Z)) =
          (ram Z E : ℤ) *
            divisorialOrder K Y W k hW ν D.1
              (by simpa [D.2.2] using D.2.1) (Additive.ofMul r)) := by
    intro Z E
    refine ⟨fun hnone => (hVal Z E).1 hnone r, fun D hsome => ?_⟩
    exact ⟨((hVal Z E).2 D hsome).1, ((hVal Z E).2 D hsome).2 r⟩
  have heq :=
    flat_pullback_normalized_divisor_equality K hX hY f hf n hn k hk W hW ν r
      N m hd hlen s img ram hFin hOrd hFiber
  exact ⟨N, s, m, hd, hlen, heq⟩

end HodgeAtoms.Stack
