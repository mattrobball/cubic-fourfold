module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleProj
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_flat_pullback
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_dm
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_separated
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_finite_type
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_flat
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_pure_relative_dimension

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Compatibility of the descended first Chern class cap operation on rational Chow groups
with rational Chow flat pullback along the projective bundle projection `p : P(G) → Y`,
where `G` is an `𝒪_Y`-module of constant rank `ρ ≥ 1` on the small etale site of a
separated finite-type Deligne–Mumford stack `Y` over a field `K`:
`p^* (c₁(L) ∩ γ) = c₁(p^* L) ∩ p^* γ` in `CH_{m + (ρ - 1) - 1}(P(G))_ℚ`
(identifying degrees `(m - 1) + (ρ - 1)` and `(m + (ρ - 1)) - 1`)
for every `γ ∈ CH_m(Y)_ℚ` and every invertible `𝒪_Y`-module `L`, where `p^*` on Chow
groups is rational Chow flat pullback, `p^* L` is the pulled-back invertible sheaf on
`P(G)`, and `c₁(-) ∩ -` is the descended first Chern operation on rational Chow groups. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part1.projective_bundle_pullback"]
theorem firstChernChowOperation_projectiveBundlePullback
    {K : Type u} [Field K] :
    let B := Spec (CommRingCat.of K)
    ∀ (Y : StackOver B) (hY : IsSeparatedDMFiniteType Y)
      (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
      [hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
      (m : ℤ)
      {ρ : ℕ} (_hρ : 1 ≤ ρ)
      (G : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
      (hG : EtaleModuleHasRank G ρ),
      let P := (stackProjectiveBundleStack Y hY.1 G hG)
      let p := (stackProjectiveBundleProj Y hY.1 G hG)
      ∃ (hP : IsSeparatedDMFiniteType P)
        (hpFlat : IsFlatMorphismDMStacks p.left)
        (hpDim : IsPureRelativeDimensionDMStacks p.left (ρ - 1)),
        let pL := rationalSectionPullbackTarget p.left hP.1 hY.1 L
        haveI : TauCeti.SheafOfModules.IsInvertible
            (R := structureSheaf P.X.toSchPseudofunctor) pL :=
          isInvertible_rationalSectionPullbackTarget p.left hP.1 hY.1 L hL
        ∀ γ : rationalChowGroup Y.X m,
          cast (congrArg (rationalChowGroup P.X)
              (sub_add_eq_add_sub m 1 ((ρ - 1 : ℕ) : ℤ)))
            (rationalChowFlatPullback hP hY p hpFlat (ρ - 1) hpDim (m - 1) (firstChernChowOperation Y hY L m γ)) =
          firstChernChowOperation P hP pL (m + ((ρ - 1 : ℕ) : ℤ))
            (rationalChowFlatPullback hP hY p hpFlat (ρ - 1) hpDim m γ) := by
  intro B Y hY L hL m ρ hρ G hG
  have hstep : ∀ (X : StackOver B) (hX : IsSeparatedDMFiniteType X) (g : StackOver.Hom X Y)
      (hgFlat : IsFlatMorphismDMStacks g.left) (n : ℕ)
      (hgDim : IsPureRelativeDimensionDMStacks g.left n) (γ : rationalChowGroup Y.X m),
      let gL := rationalSectionPullbackTarget g.left hX.1 hY.1 L
      haveI : TauCeti.SheafOfModules.IsInvertible
          (R := structureSheaf X.X.toSchPseudofunctor) gL :=
        isInvertible_rationalSectionPullbackTarget g.left hX.1 hY.1 L hL
      cast (congrArg (rationalChowGroup X.X) (sub_add_eq_add_sub m 1 (n : ℤ)))
        (rationalChowFlatPullback hX hY g hgFlat n hgDim (m - 1)
          (firstChernChowOperation Y hY L m γ)) =
      firstChernChowOperation X hX gL (m + (n : ℤ))
        (rationalChowFlatPullback hX hY g hgFlat n hgDim m γ) := by
    intro X hX g hgFlat n hgDim γ
    exact (firstChow_flatPullback hX hY g hgFlat n hgDim L m γ).symm
  have hP : IsSeparatedDMFiniteType (stackProjectiveBundleStack Y hY.1 G hG) :=
    ⟨stackProjectiveBundle_isDeligneMumford hY.1 G hG,
      HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 G hG,
      stackProjectiveBundle_isFiniteType hY.1 hY.2.2 G hG⟩
  have hpFlat : IsFlatMorphismDMStacks (stackProjectiveBundleProj Y hY.1 G hG).left :=
    stackProjectiveBundle_isFlat hY.1 G hG
  have hpDim : IsPureRelativeDimensionDMStacks (stackProjectiveBundleProj Y hY.1 G hG).left (ρ - 1) :=
    stackProjectiveBundle_isPureRelativeDimension hY.1 G hρ hG
  exact ⟨hP, hpFlat, hpDim,
    hstep (stackProjectiveBundleStack Y hY.1 G hG) hP
      (stackProjectiveBundleProj Y hY.1 G hG) hpFlat (ρ - 1) hpDim⟩

end HodgeAtoms.Stack
