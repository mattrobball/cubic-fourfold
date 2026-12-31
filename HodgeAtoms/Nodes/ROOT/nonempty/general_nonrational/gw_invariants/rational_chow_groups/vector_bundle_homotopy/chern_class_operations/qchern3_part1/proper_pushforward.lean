module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_proper_pushforward

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Projection formula for the first Chern class cap operation on rational Chow groups: for
a proper morphism `u : Y' → Y` of separated finite-type Deligne–Mumford stacks over a field
`K` and an invertible `𝒪_Y`-module `L`,
`u_* (c₁(u^* L) ∩ γ) = c₁(L) ∩ u_* γ` in `CH_{m-1}(Y)_ℚ`
for every `γ ∈ CH_m(Y')_ℚ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part1.proper_pushforward"]
theorem firstChernChowOperation_proper_pushforward
    {K : Type u} [Field K] :
    let B := Spec (CommRingCat.of K)
    let Good (X : StackOver B) := IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X
    ∀ (Y : StackOver B) (hY : Good Y)
      (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
      [hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
      (m : ℤ)
      (Y' : StackOver B) (hY' : Good Y')
      (u : StackOver.Hom Y' Y) (hu : IsProperMorphismDMStacks hY' hY u)
      (γ : rationalChowGroup Y'.X m),
      let uL := rationalSectionPullbackTarget u.left hY'.1 hY.1 L
      haveI : TauCeti.SheafOfModules.IsInvertible
          (R := structureSheaf Y'.X.toSchPseudofunctor) uL :=
        isInvertible_rationalSectionPullbackTarget u.left hY'.1 hY.1 L hL
      chowProperPushforward K (m - 1) hY' hY u hu (firstChernChowOperation Y' hY' uL m γ) =
        firstChernChowOperation Y hY L m (chowProperPushforward K m hY' hY u hu γ) := by
  intro B Good Y hY L hL m Y' hY' u hu γ
  exact (firstChow_properPushforward hY' hY u hu L m γ).symm

end HodgeAtoms.Stack
