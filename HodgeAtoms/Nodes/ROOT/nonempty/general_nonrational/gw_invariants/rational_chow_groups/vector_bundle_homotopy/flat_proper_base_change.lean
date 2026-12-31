module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward.api
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.drop_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.pullback_proper
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends_public.cyclePushforward_preservesRationalEquivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
import TauCeti.AlgebraicGeometry.Geometrically.FunctionField
import TauCeti.AlgebraicGeometry.Scheme.DiscreteValuationStalk
import TauCeti.AlgebraicGeometry.Scheme.FunctionField

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u


/-- Flat pullback commutes with proper pushforward in a cartesian square of
separated finite-type Deligne--Mumford stacks over a field. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change"]
theorem flatProperBaseChange {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (g : StackOver.Hom Y' Y) (hg : IsFlatMorphismDMStacks g.left)
    (n : ℕ) (hgn : IsPureRelativeDimensionDMStacks g.left n)
    (hg' : IsFlatMorphismDMStacks (StackOver.twoFibreProductFst p g).left)
    (hg'n : IsPureRelativeDimensionDMStacks
      (StackOver.twoFibreProductFst p g).left n) (k : ℤ) :
    let X' := StackOver.twoFibreProduct p g
    let p' : StackOver.Hom X' Y' := StackOver.twoFibreProductSnd p g
    let g' : StackOver.Hom X' X := StackOver.twoFibreProductFst p g
    ∃ hX' : IsDeligneMumford X'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X',
      ∃ hp' : IsProperMorphismDMStacks hX' hY' p',
        ((rationalChowFlatPullback hY' hY g hg n hgn k).comp
            (chowProperPushforward K k hX hY p hp) :
          rationalChowGroup X.X k →ₗ[ℚ] rationalChowGroup Y'.X (k + (n : ℤ))) =
          (chowProperPushforward K (k + (n : ℤ)) hX' hY' p' hp').comp
            (rationalChowFlatPullback hX' hX g' hg' n hg'n k) := by
  classical
  dsimp only
  obtain ⟨hsep, hdm⟩ := product_separated_dm_stack p g hX.2.2 hY.2.2 hY'.2.2
    hX.2.1 hY.2.1 hY'.2.1 hX.1 hY.1 hY'.1
  have hft := twoFibreProduct_finiteType p g hX.1 hY.1 hY'.1
    hX.2.1 hY.2.1 hY'.2.1 hX.2.2 hY.2.2 hY'.2.2
  have hX' := And.intro hdm (And.intro hsep hft)
  have hp' := pullback_proper p g hX hY hY' hp
  let p' := StackOver.twoFibreProductSnd p g
  let g' := StackOver.twoFibreProductFst p g
  let flatG := flatPullbackCycleMap hY' hY g hg n hgn
    (flat_pullback_dimension_over_field K hY' hY g hg n hgn) k
  let flatG' := flatPullbackCycleMap hX' hX g' hg' n hg'n
    (flat_pullback_dimension_over_field K hX' hX g' hg' n hg'n) k
  let pushP := cyclePushforward hX hY p hp k
  let pushP' := cyclePushforward hX' hY' p' hp' (k + (n : ℤ))
  refine ⟨hX', hp', ?_⟩
  have hcycles : flatG.comp pushP = pushP'.comp flatG' := by
    apply Finsupp.lhom_ext
    intro w c
    have hs : Finsupp.single w c = c • Finsupp.single w (1 : ℚ) := by simp
    rw [hs, map_smul, map_smul]
    congr 1
    change flatG (pushP (Finsupp.single w 1)) = pushP' (flatG' (Finsupp.single w 1))
    let V := Classical.choose (reducedImageFactorization hX hY p hp w.1)
    by_cases hV : V.dimension = WithBot.some (Int.toNat k : ℕ∞)
    · let v := (⟨V, hV, w.2.2⟩ :
          {A : IntegralClosedSubstack Y // A.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧
            0 ≤ k})
      let a := pushP (Finsupp.single w 1) v
      have himage : pushP (Finsupp.single w 1) = a • Finsupp.single v 1 := by
        have hsupp : ∃ b, pushP (Finsupp.single w 1) = Finsupp.single v b := by
          simp only [pushP, cyclePushforward_eq, Finsupp.linearCombination_single, one_smul]
          split
          · exact ⟨_, rfl⟩
          · rename_i h
            exact (h ⟨hV, w.2.2⟩).elim
        obtain ⟨b, hb⟩ := hsupp
        have hab : a = b := by simp [a, hb]
        rw [hb, hab, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [himage, map_smul]
      ext T
      exact (flatProperBaseChangeCoefficient hX hY hY' p hp g hg n hgn
        g' rfl hg' hg'n hX' hp' k w.1 w.2.1 w.2.2 hV T).symm
    · have hPush : pushP (Finsupp.single w 1) = 0 := by
        simp only [pushP, cyclePushforward_eq, Finsupp.linearCombination_single, one_smul]
        split
        · rename_i h
          exact (hV h.1).elim
        · rfl
      rw [hPush, map_zero]
      exact (flatProperBaseChangeDropDimension hX hY hY' p hp g hg n hgn
        g' rfl hg' hg'n hX' hp' k w.1 w.2.1 w.2.2 (fun h => hV (h.trans w.2.1))).symm
  let R := rationalEquivalenceSubspace K X hX k
  let S := rationalEquivalenceSubspace K Y hY k
  let R' := rationalEquivalenceSubspace K (StackOver.twoFibreProduct p g) hX' (k + (n : ℤ))
  let S' := rationalEquivalenceSubspace K Y' hY' (k + (n : ℤ))
  let push := R.mapQ S pushP (Submodule.map_le_iff_le_comap.mp
    (cyclePushforward_preservesRationalEquivalence K k hX hY p hp))
  let push' := R'.mapQ S' pushP' (Submodule.map_le_iff_le_comap.mp
    (cyclePushforward_preservesRationalEquivalence K (k + (n : ℤ)) hX' hY' p' hp'))
  have hquot : (FlatPullback K hY' hY g hg n hgn k).comp push =
      push'.comp (FlatPullback K hX' hX g' hg' n hg'n k) := by
    apply LinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := R.mkQ_surjective x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, FlatPullback_mkQ]
    erw [FlatPullback_mkQ]
    change S'.mkQ (flatG (pushP z)) = S'.mkQ (pushP' (flatG' z))
    exact congrArg S'.mkQ (LinearMap.congr_fun hcycles z)
  let eX := (rationalChowQuotientComparison X hX k).exists.choose
  let eY' := (rationalChowQuotientComparison Y' hY' (k + (n : ℤ))).exists.choose
  apply LinearMap.ext
  intro x
  simp only [chowProperPushforward, rationalChowFlatPullback, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact congrArg eY' (LinearMap.congr_fun hquot (eX.symm x))

end HodgeAtoms.Stack
