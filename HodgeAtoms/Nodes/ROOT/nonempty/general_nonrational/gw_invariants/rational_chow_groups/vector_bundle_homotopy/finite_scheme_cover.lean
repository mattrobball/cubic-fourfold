module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_chow_quotient_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.finite_surjective_scheme_cover_dm_stack
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.exists_finite_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.pushforward_surjective

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

local notation "B" => Spec (CommRingCat.of ℂ)
local notation "schemeOverAsStack" Z =>
  StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (Over.hom Z)))

/-- A separated finite-type Deligne–Mumford stack over ℂ admits a finite surjective scheme
cover. For each such cover, the proper pushforward on rational cycles induces a surjection
on the rational Chow groups in every integer degree. The induced map is the quotient map
transported through the canonical comparisons with the rational Chow groups. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover"]
theorem finiteSchemeCover (X : StackOver B)
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X) :
    (∃ (Z : Over B) (p : StackOver.Hom (schemeOverAsStack Z) X),
      IsFiniteSurjectiveSchemeCoverDMStack X Z p) ∧
    (∀ (Z : Over B) (p : StackOver.Hom (schemeOverAsStack Z) X),
      IsFiniteSurjectiveSchemeCoverDMStack X Z p →
        ∃ (hZ : IsDeligneMumford (schemeOverAsStack Z).X ∧
            dmFiniteTypeProperStacks.IsSeparatedStack (schemeOverAsStack Z) ∧
            dmFiniteTypeProperStacks.IsFiniteTypeStack (schemeOverAsStack Z))
          (hp : IsProperMorphismDMStacks hZ hX p),
          ∀ k : ℤ,
            let RZ := rationalEquivalenceSubspace ℂ (schemeOverAsStack Z) hZ k
            let RX := rationalEquivalenceSubspace ℂ X hX k
            let push := cyclePushforward hZ hX p hp k
            let eZ := (rationalChowQuotientComparison (schemeOverAsStack Z) hZ k).exists.choose
            let eX := (rationalChowQuotientComparison X hX k).exists.choose
            ∃ h : RZ ≤ RX.comap push,
              Function.Surjective (eX.toLinearMap ∘ₗ RZ.mapQ RX push h ∘ₗ eZ.symm.toLinearMap)) := by
  constructor
  · exact finiteSchemeCoverExists X hX
  · intro Z p hcover
    exact finiteSchemeCoverPushforwardSurjective X hX Z p hcover

end HodgeAtoms.Stack
