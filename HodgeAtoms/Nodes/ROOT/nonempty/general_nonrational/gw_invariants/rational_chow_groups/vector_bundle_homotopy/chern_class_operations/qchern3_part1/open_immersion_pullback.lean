module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_flat_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.representable_open_immersion_flat_pure_zero

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Compatibility of the first Chern class cap operation with flat pullback along a
representable open immersion `g : Y' → Y` of separated finite-type Deligne–Mumford stacks
over a field `K`: `g^* (c₁(L) ∩ γ) = c₁(g^* L) ∩ g^* γ` in `CH_{(m+0)-1}(Y')_ℚ`
(up to the canonical degree `m - 1 + 0 = (m + 0) - 1` identification)
for every `γ ∈ CH_m(Y)_ℚ` and every invertible `𝒪_Y`-module `L`, with `g` flat of pure
relative dimension `0`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part1.open_immersion_pullback"]
theorem firstChernChowOperation_openImmersionPullback
    {K : Type u} [Field K] :
    let B := Spec (CommRingCat.of K)
    let Good (X : StackOver B) := IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X
    ∀ (Y : StackOver B) (hY : Good Y)
      (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
      [hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
      (m : ℤ)
      (Y' : StackOver B) (hY' : Good Y') (g : StackOver.Hom Y' Y),
      representableOpenImmersion Y.X.toSchPseudofunctor Y'.X.toSchPseudofunctor g.left →
      ∃ (hgFlat : IsFlatMorphismDMStacks g.left)
        (hgDim : IsPureRelativeDimensionDMStacks g.left 0),
        let gL := rationalSectionPullbackTarget g.left hY'.1 hY.1 L
        haveI : TauCeti.SheafOfModules.IsInvertible
            (R := structureSheaf Y'.X.toSchPseudofunctor) gL :=
          isInvertible_rationalSectionPullbackTarget g.left hY'.1 hY.1 L hL
        ∀ γ : rationalChowGroup Y.X m,
          cast (congrArg (rationalChowGroup Y'.X) (sub_add_eq_add_sub m 1 (0 : ℕ)))
            (rationalChowFlatPullback hY' hY g hgFlat 0 hgDim (m - 1) (firstChernChowOperation Y hY L m γ)) =
          firstChernChowOperation Y' hY' gL (m + (0 : ℕ))
            (rationalChowFlatPullback hY' hY g hgFlat 0 hgDim m γ) := by
  intro B Good Y hY L hL m Y' hY' g hgOpen
  obtain ⟨hgFlat, hgDim⟩ := representableOpenImmersion_flat_pure_zero g.left hgOpen
  refine ⟨hgFlat, hgDim, ?_⟩
  intro gL γ
  exact (firstChow_flatPullback hY' hY g hgFlat 0 hgDim L m γ).symm

end HodgeAtoms.Stack
