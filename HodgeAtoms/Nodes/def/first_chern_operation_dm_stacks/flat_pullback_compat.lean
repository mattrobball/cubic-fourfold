module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernCapGenerator
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_cap_generator_eq_of_choice
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.restrict_pullback_tensor_power_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.normalized_divisor_of_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.section_divisor_flat_pullback_normalized
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.left_eval
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.right_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_length_unique
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.cap_generator_component
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.cast_cyclePushforward_normalizedDivisor
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Cycle-level projection formula for the first Chern operation under flat pullback:
`c₁(g^*L) ∩ (flat pullback of α)` equals the flat Chow pullback of `c₁(L) ∩ α`
(up to the degree cast `(m - 1) + n = m + n - 1`). -/
@[blueprint "first_chern_operation_dm_stacks_flat_pullback_compat"]
theorem firstChernOperationDMStacks_flatPullback
    {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (g : StackOver.Hom X Y) (hg : IsFlatMorphismDMStacks g.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks g.left n)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    (m : ℤ) (α : rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 m) :
    @firstChernOperationDMStacks K _ X hX
      (rationalSectionPullbackTarget g.left hX.1 hY.1 L)
      (isInvertible_rationalSectionPullbackTarget g.left hX.1 hY.1 L hL)
      (m + (n : ℤ))
      (flatPullbackCycleMap hX hY g hg n hn
        (flat_pullback_dimension_over_field K hX hY g hg n hn) m α) =
      cast (congrArg (rationalChowGroup X.X)
        (by omega : (m - 1) + (n : ℤ) = m + (n : ℤ) - 1))
        (rationalChowFlatPullback hX hY g hg n hn (m - 1)
          (firstChernOperationDMStacks Y hY L m α)) := by
  have hid : ∀ {a b : ℤ} (hab : a = b) (y : rationalChowGroup X.X a),
      ((hab ▸ (LinearMap.id : rationalChowGroup X.X a →ₗ[ℚ] rationalChowGroup X.X a)) :
          rationalChowGroup X.X a →ₗ[ℚ] rationalChowGroup X.X b) y =
        cast (congrArg (rationalChowGroup X.X) hab) y := by
    intro a b hab y; cases hab; rfl
  have hdeg : (m - 1) + (n : ℤ) = m + (n : ℤ) - 1 := by omega
  let pL := rationalSectionPullbackTarget g.left hX.1 hY.1 L
  have hpL : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf X.X.toSchPseudofunctor) pL :=
    isInvertible_rationalSectionPullbackTarget g.left hX.1 hY.1 L hL
  let A : rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 m →ₗ[ℚ]
      rationalChowGroup X.X (m + (n : ℤ) - 1) :=
    (@firstChernOperationDMStacks K _ X hX pL hpL (m + (n : ℤ))).comp
      (flatPullbackCycleMap hX hY g hg n hn
        (flat_pullback_dimension_over_field K hX hY g hg n hn) m)
  let Bmap : rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 m →ₗ[ℚ]
      rationalChowGroup X.X (m + (n : ℤ) - 1) :=
    ((hdeg ▸ (LinearMap.id :
        rationalChowGroup X.X ((m - 1) + (n : ℤ)) →ₗ[ℚ]
          rationalChowGroup X.X ((m - 1) + (n : ℤ)))) :
      rationalChowGroup X.X ((m - 1) + (n : ℤ)) →ₗ[ℚ]
        rationalChowGroup X.X (m + (n : ℤ) - 1)).comp
      ((rationalChowFlatPullback hX hY g hg n hn (m - 1)).comp
        (firstChernOperationDMStacks Y hY L m))
  have hAB : A = Bmap := by
    apply Finsupp.lhom_ext
    intro Wsub q
    have h1 : A (Finsupp.single Wsub 1) = Bmap (Finsupp.single Wsub 1) := by
      letI : Finite {Z : IntegralClosedSubstack X //
          IsInverseImageComponent g Wsub.1 Z} :=
        inverse_image_components_finite hX hY g hg Wsub.1
      letI : Fintype {Z : IntegralClosedSubstack X //
          IsInverseImageComponent g Wsub.1 Z} := Fintype.ofFinite _
      let hWsub := wholeIntegralClosedSubstack Y Wsub.1
      let hWDM : IsDeligneMumford Wsub.1.W.toStack := hWsub.isDeligneMumford
      have hall : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
          (x : (Wsub.1.W.toStackOver Y).X.toSchPseudofunctor.obj T),
          hWsub.W.objects.prop T x :=
        fun T x => by
          change (ClosedSubstack.top Wsub.1.W.toStack).objects.prop T x
          rw [ClosedSubstack.top_objects_prop]
          trivial
      let LW := restrictLineBundleToSubstack
        (ClosedSubstack.inclusionOver Y Wsub.1.W).left hY.1 hWDM L
      have hLWInv := isInvertible_restrictLineBundleToSubstack Y hY.1 L Wsub.1
      have hSec := @exists_tensorPower_nonzero_rationalSection _
        (Wsub.1.W.toStackOver Y) hWsub hall LW hLWInv
      let N : ℕ := Classical.choose hSec
      have hN : 1 ≤ N := Classical.choose (Classical.choose_spec hSec)
      let LN_pow := (TauCeti.SheafOfModules.nFoldSheafTensorPower
        (structureSheafCommRing Wsub.1.W.toStack.toSchPseudofunctor) LW N).1
      let LN : SheafOfModules.{u + 1} (structureSheaf Wsub.1.W.toStack.toSchPseudofunctor) :=
        (SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison Wsub.1.W.toStack).inv).obj LN_pow
      have hSec' : ∃ s : rationalSection Wsub.1.W.toStack LN,
          s ≠ zeroRationalSection Wsub.1.W.toStack LN :=
        (congrArg
          (fun f =>
            let M := (SheafOfModules.restrictScalars.{u + 1} f).obj LN_pow
            ∃ s : rationalSection Wsub.1.W.toStack M,
              s ≠ zeroRationalSection Wsub.1.W.toStack M)
          (structureSheaf_to_ringCatSheaf_isIso Wsub.1.W.toStack hWDM).2).mp
          (Classical.choose_spec (Classical.choose_spec hSec))
      obtain ⟨s, hs⟩ := hSec'
      have hPowInv := isInvertible_nFoldSheafTensorPower
        (structureSheafCommRing Wsub.1.W.toStack.toSchPseudofunctor) LW N hN (hE := hLWInv)
      have hLNInv : TauCeti.SheafOfModules.IsInvertible
          (R := structureSheaf Wsub.1.W.toStack.toSchPseudofunctor) LN :=
        isInvertible_restrictScalars_of_isIso
          (structureSheafComparison Wsub.1.W.toStack).inv LN_pow (hM := hPowInv)
      obtain ⟨ν⟩ := IntegralSubstack.dmStackNormalization_exists K Y Wsub.1
      have hWdim_if : Wsub.1.dimension =
          if 0 ≤ (m - 1) + 1 then (((m - 1) + 1).toNat : WithBot ℕ∞) else ⊥ := by
        have hm1 : (m - 1) + 1 = m := by omega
        rw [hm1, if_pos Wsub.2.2]
        exact Wsub.2.1
      obtain ⟨φ, hcomm, NZ, sZ, hsZ, coeff, _hd, _hk, _hpull, hlen, hcycle⟩ :=
        sectionDivisor_flatPullback_normalized K hX hY g hg n hn (m - 1) Wsub.1
          hWdim_if LN hLNInv s hs ν
      have hLHS := firstChernOperationDMStacks_flatPullback_leftEval hX hY g hg n hn L m
        Wsub N hN hLNInv φ hcomm NZ sZ hsZ coeff hlen
      have hRHS := firstChernOperationDMStacks_flatPullback_rightEval hX hY g hg n hn L m
        Wsub N hN hLNInv s hs ν φ NZ sZ hsZ coeff hcycle hdeg
      exact hLHS.trans hRHS.symm
    have hq : Finsupp.single Wsub q = q • Finsupp.single Wsub (1 : ℚ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hq, map_smul, map_smul, h1]
  have key := congrArg (fun f => f α) hAB
  dsimp only [A, Bmap, LinearMap.comp_apply] at key
  rw [hid hdeg] at key
  exact key

end HodgeAtoms.Stack
