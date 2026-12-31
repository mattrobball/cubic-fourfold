module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_vfc_from_pot_on_slice

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u₁ u₂


set_option cleanup.letToHave false in
/-- For every smooth connected projective complex variety `Y` of relative dimension `d` over
`Spec ℂ`, integer `n ≥ 0`, and homology class `β ∈ H₂(Y(ℂ), ℤ)`, on the universal relative
stable-map morphism `p : M → B_n` equipped with the relative perfect obstruction theory `(E, φ)`,
the intrinsic relative normal cone `C_{M/B_n} ↪ Ecal`, and the Behrend–Fantechi virtual fundamental
class `z = [M]^vir` constructed by `behrendFantechiZeroSectionClass`:
- the smooth Artin base `B_n` has dimension `baseDim = n - 3` at every geometric point;
- the intrinsic relative normal cone `C_{M/B_n}` has pure dimension `baseDim = n - 3`;
- for every global two-term presentation `G : [G⁻¹ → G⁰] ≃ E`, on each piece of the adapted
  finite clopen partition `partition`, the dual bundle `G₁ = (G⁻¹)^∨` has rank `(P i).r`, the
  torsor projection `G₁ → Ecal` has pure relative dimension `g₀` (the rank of `G⁰`), the pulled-back
  cone `C_G` has pure dimension `baseDim + g₀`, and on every nonempty piece the virtual relative
  rank of `E` satisfies `g₀ - (P i).r = d + c₁(T_Y) · β`, where `c₁(T_Y) = c₁(det T_Y)` and the
  pairing is the integral cohomology–homology pairing `(tangentFirstChernClass Y.over d).2.2 β`;
- the virtual fundamental class `z = [M]^vir` lies in `CH_D(M)_ℚ` for
  `D = d + c₁(T_Y) · β + n - 3` (its degree-`D` component `z D` is in `rationalChowGroup M D` and
  `z k = 0` for all `k ≠ D`);
- if `D < 0`, then `CH_D(M)_ℚ` is subsingleton (`CH_D(M)_ℚ = 0`) and `z D = 0`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree"]
theorem expectedDimensionAndChowDegree
    (Y : SmoothProjectiveComplexVariety) (d : ℕ)
    [SmoothOfRelativeDimension d Y.structureMap]
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    ∃ z : RationalChowDegreeFamily (stableMapDMRealization Y n β).X,
      StableMapVirtualClassWithDegree.{u₁, u₂} Y d n β z := by
  let Q (z : RationalChowDegreeFamily (stableMapDMRealization Y n β).X)
      {B C : StackInGroupoids.{0}}
      (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
      (q : StackInGroupoids.Hom C B) : Prop :=
    IsVirtualFundamentalClassOnSlice Y d n β (stableMapDMRealization Y n β) p q
      (TauCeti.Stack.twoFiberProduct.fst p q) (TauCeti.Stack.twoFiberProduct.snd p q)
      (twoFibreProductComm p q) (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p q h F) z
  refine Exists.elim (stableMapUniversalSquareWith_exists_extra_of_imp
    (Y := Y) (n := n) (β := β) (Q := Q) (stableMapRelativePOT Y n β) ?step) ?finish
  case finish =>
    intro z hz
    refine ⟨z, ?_⟩
    rw [StableMapVirtualClassWithDegree_eq]
    exact (isVirtualFundamentalClass_iff_of_dimension Y d n β z).2 hz
  case step =>
    intro B C p q hRel
    -- Identify the two presentations of the stack over the base first, then transport
    -- the maps, comparison cell and target-lift predicate on that same square.
    have transportData :
        ∀ {m₁ m₂ : StackOver (Spec (CommRingCat.of ℂ))} (hm : m₁ = m₂)
          {U₁ U₂ : StackInGroupoids.{0}} (hU : U₁ = U₂)
          {p₁ : StackInGroupoids.Hom m₁.X B} {p₂ : StackInGroupoids.Hom m₂.X B} (hp : HEq p₁ p₂)
          {π₁ : StackInGroupoids.Hom U₁ m₁.X} {π₂ : StackInGroupoids.Hom U₂ m₂.X} (hπ : HEq π₁ π₂)
          {ρ₁ : StackInGroupoids.Hom U₁ C} {ρ₂ : StackInGroupoids.Hom U₂ C} (hρ : HEq ρ₁ ρ₂)
          {e₁ : @CategoryTheory.Iso _ (CategoryTheory.Pseudofunctor.StrongTrans.homCategory
            (F := U₁.toSchPseudofunctor) (G := B.toSchPseudofunctor)) (π₁.vcomp p₁) (ρ₁.vcomp q)}
          {e₂ : @CategoryTheory.Iso _ (CategoryTheory.Pseudofunctor.StrongTrans.homCategory
            (F := U₂.toSchPseudofunctor) (G := B.toSchPseudofunctor)) (π₂.vcomp p₂) (ρ₂.vcomp q)}
          (he : HEq e₁ e₂)
          {L₁ : StackInGroupoids.Hom C (schemeStack (Spec (CommRingCat.of ℂ))) →
            StackInGroupoids.Hom U₁ (schemeStack Y.scheme) → Prop}
          {L₂ : StackInGroupoids.Hom C (schemeStack (Spec (CommRingCat.of ℂ))) →
            StackInGroupoids.Hom U₂ (schemeStack Y.scheme) → Prop}
          (hL : HEq L₁ L₂),
          Nonempty (StableMapRelativePOTData Y.structureMap ((n : ℤ) - 3) m₁ p₁ q π₁ ρ₁ e₁ L₁) →
          Nonempty (StableMapRelativePOTData Y.structureMap ((n : ℤ) - 3) m₂ p₂ q π₂ ρ₂ e₂ L₂) := by
      intro m₁ m₂ hm U₁ U₂ hU p₁ p₂ hp π₁ π₂ hπ ρ₁ ρ₂ hρ e₁ e₂ he L₁ L₂ hL h
      cases hm
      cases hU
      cases hp
      cases hπ
      cases hρ
      cases he
      cases hL
      exact h
    refine Exists.elim (@stableMapVfcFromPotOnSlice Y d inferInstance n β
      ?m ?hm B C ?U ?p q ?π ?ρ ?e ?L ?hSq ?hRel) (fun z hz => ?result)
    case result =>
      refine ⟨?zVal, ?hzVal⟩
      case hzVal => exact hz
    case hm => rfl
    case hSq => exact ⟨p, HEq.rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
    case hRel =>
      exact transportData (stableMapDMRealization_eq Y n β).symm rfl
        HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl hRel

end HodgeAtoms.Stack
