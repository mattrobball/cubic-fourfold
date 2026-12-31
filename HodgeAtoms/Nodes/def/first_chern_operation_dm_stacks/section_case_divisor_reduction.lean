module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernCapGenerator
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation.api
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.basis_cycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_length_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_components_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.fundamental_class_single
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The first Chern operation on the flat pullback of the fundamental class of an integral
closed substack is the weighted sum over the inverse-image components of the cap generators. -/
theorem firstChernChowOperation_flatPullback_integral
    {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (q : StackOver.Hom X Y) (hq : IsFlatMorphismDMStacks q.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks q.left n)
    (L : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor))
    [hL : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf X.X.toSchPseudofunctor) L]
    (W : IntegralClosedSubstack Y) (k : ℤ)
    (hWdim : W.dimension = WithBot.some (Int.toNat k : ℕ∞)) (hk : 0 ≤ k) :
    letI : Finite {Z : IntegralClosedSubstack X // IsInverseImageComponent q W Z} :=
      inverse_image_components_finite hX hY q hq W
    letI : Fintype {Z : IntegralClosedSubstack X // IsInverseImageComponent q W Z} :=
      Fintype.ofFinite _
    firstChernChowOperation X hX L (k + (n : ℤ))
        (rationalChowFlatPullback hX hY q hq n hn k
          (closedSubstackFundamentalChowClass Y hY W.W k)) =
      ∑ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent q W Z},
        (Classical.choose (inverse_image_length_exists hX hY q W Z.1 Z.2)) •
          firstChernCapGenerator X hX L Z.1 (k + (n : ℤ)) := by
  classical
  let _ : Finite {Z : IntegralClosedSubstack X // IsInverseImageComponent q W Z} :=
    inverse_image_components_finite hX hY q hq W
  let _ : Fintype {Z : IntegralClosedSubstack X // IsInverseImageComponent q W Z} :=
    Fintype.ofFinite _
  let eY := (rationalChowQuotientComparison Y hY k).exists.choose
  let eX := (rationalChowQuotientComparison X hX (k + (n : ℤ))).exists.choose
  let αW : rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 k :=
    Finsupp.single ⟨W, hWdim, hk⟩ (1 : ℚ)
  have hWclass : closedSubstackFundamentalChowClass Y hY W.W k =
      eY (Submodule.Quotient.mk αW) :=
    closedSubstackFundamentalChowClass_eq_quotient_single hY W k ⟨hWdim, hk⟩
  change firstChernChowOperation X hX L (k + (n : ℤ))
      (rationalChowFlatPullback hX hY q hq n hn k
        (closedSubstackFundamentalChowClass Y hY W.W k)) = _
  rw [hWclass]
  change firstChernChowOperation X hX L (k + (n : ℤ))
      (eX (FlatPullback K hX hY q hq n hn k (eY.symm (eY (Submodule.Quotient.mk αW))))) = _
  rw [LinearEquiv.symm_apply_apply]
  have hMapQ : FlatPullback K hX hY q hq n hn k (Submodule.Quotient.mk αW) =
      Submodule.Quotient.mk (flatPullbackCycleMap hX hY q hq n hn
        (private_decl% (flat_pullback_dimension_over_field K hX hY q hq n hn)) k αW) := by
    rw [FlatPullback_mkQ]
    exact Submodule.mapQ_apply _ _ _ _
  rw [hMapQ]
  dsimp only [eX]
  rw [firstChernChowOperation_mk]
  have hcycle : flatPullbackCycleMap hX hY q hq n hn
      (private_decl% (flat_pullback_dimension_over_field K hX hY q hq n hn)) k αW =
      ∑ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent q W Z},
        Finsupp.single ⟨Z.1,
          flat_pullback_dimension_over_field K hX hY q hq n hn k W hWdim hk Z.1 Z.2,
          add_nonneg hk (Int.natCast_nonneg n)⟩
        (Classical.choose (inverse_image_length_exists hX hY q W Z.1 Z.2)) := by
    unfold flatPullbackCycleMap
    rw [Finsupp.linearCombination_single]
    rw [flatPullbackBasisCycle]
    rw [one_smul]
  rw [hcycle]
  unfold firstChernOperationDMStacks
  rw [map_sum]
  refine Finset.sum_congr rfl fun Z _ => ?_
  rw [Finsupp.linearCombination_single]

end HodgeAtoms.Stack
