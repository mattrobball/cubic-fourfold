module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.qrr_flow
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_chern_character_eq
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution_chern_character.api
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character.api
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_polynomial_operation.api
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total_commute
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.chern_polynomial_operation_proper_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import HodgeAtoms.Nodes.def.chow.virtual_localization.localized_top_chern_cap_biprod.chern_cap_iso
import HodgeAtoms.Nodes.def.chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.chern_polynomial_operation_proper_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped IsMulCommutative
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])

variable {Y : SmoothProjectiveComplexVariety} {n : ℕ}
  {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}

/-- Chern character operations computed by `dmStackChernCharacter` are unchanged by an
isomorphism of the underlying small étale finite locally free modules. -/
theorem dmStackChernCharacter_eq_of_toEtale_iso
    (Y : StackOver (Spec (.of ℂ)))
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (A B : StackFiniteLocallyFreeModule Y.X) (s : ℕ)
    (hA : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (A.pullback x).rank t = s)
    (hB : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (B.pullback x).rank t = s)
    (e : stackFiniteLocallyFree_toEtale A ≅ stackFiniteLocallyFree_toEtale B)
    (k : ℕ) (m : ℤ) :
    (dmStackChernCharacter Y hY).1 A s hA k m =
      (dmStackChernCharacter Y hY).1 B s hB k m := by
  classical
  let R := Module.End ℚ (DirectSum ℤ fun d => rationalChowGroup Y.X d)
  have hchr : ∀ (F : StackFiniteLocallyFreeModule Y.X) (r : ℕ)
      (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (F.pullback x).rank t = r),
      (dmStackChernCharacter Y hY).1 F r hF k m =
        chernPolynomialOperation Y hY F r hF
          (TauCeti.chernCharacterPolynomial r k) k m :=
    fun F r hF => ((dmStackChernCharacter_def Y hY).1 F r hF k m)
  -- equality of total Chern operations, degree by degree
  have htot : ∀ j : ℕ,
      chernOperationTotal Y hY A s hA j = chernOperationTotal Y hY B s hB j := by
    intro j
    refine DirectSum.linearMap_ext ℚ fun d => LinearMap.ext fun γ => ?_
    change chernOperationTotal Y hY A s hA j
        (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) d γ) =
      chernOperationTotal Y hY B s hB j
        (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) d γ)
    rw [chernOperationTotal_lof, chernOperationTotal_lof]
    congr 1
    exact chernOperationsDMStacks_eq_of_toEtale_iso Y hY A B s hA hB e j d γ
  have : IsMulCommutative (Algebra.adjoin ℚ (Set.range fun i : Fin s =>
      chernOperationTotal Y hY A s hA (i + 1))) :=
    Algebra.isMulCommutative_adjoin ℚ <| by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
      exact chernOperationTotal_commute Y hY A A s s hA hA (a + 1) (b + 1)
  have : IsMulCommutative (Algebra.adjoin ℚ (Set.range fun i : Fin s =>
      chernOperationTotal Y hY B s hB (i + 1))) :=
    Algebra.isMulCommutative_adjoin ℚ <| by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
      exact chernOperationTotal_commute Y hY B B s s hB hB (a + 1) (b + 1)
  rw [hchr A s hA, hchr B s hB]
  apply LinearMap.ext
  intro γ
  rw [chernPolynomialOperation_apply Y hY A s hA
      (TauCeti.chernCharacterPolynomial s k) k m γ,
    chernPolynomialOperation_apply Y hY B s hB
      (TauCeti.chernCharacterPolynomial s k) k m γ]
  -- the value of the polynomial only depends on the values of its variables
  let fA : Fin s → Algebra.adjoin ℚ (Set.range fun i : Fin s =>
      chernOperationTotal Y hY A s hA (i + 1)) := fun i =>
    ⟨chernOperationTotal Y hY A s hA (i + 1), Algebra.subset_adjoin ⟨i, rfl⟩⟩
  let fB : Fin s → Algebra.adjoin ℚ (Set.range fun i : Fin s =>
      chernOperationTotal Y hY B s hB (i + 1)) := fun i =>
    ⟨chernOperationTotal Y hY B s hB (i + 1), Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hval : (MvPolynomial.aeval fA (TauCeti.chernCharacterPolynomial s k)).val =
      (MvPolynomial.aeval fB (TauCeti.chernCharacterPolynomial s k)).val := by
    induction (TauCeti.chernCharacterPolynomial s k) using MvPolynomial.induction_on with
    | C a =>
        simp only [MvPolynomial.aeval_C, Subalgebra.coe_algebraMap]
    | add p q hp hq =>
        rw [map_add (MvPolynomial.aeval fA) p q,
          map_add (MvPolynomial.aeval fB) p q]
        exact congrArg₂ (· + ·) hp hq
    | mul_X p i hp =>
        rw [map_mul (MvPolynomial.aeval fA) p (MvPolynomial.X i),
          map_mul (MvPolynomial.aeval fB) p (MvPolynomial.X i),
          MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        exact congrArg₂ (· * ·) hp (htot (i.val + 1))
  rw [hval]

/-- The index Chern character operation commutes with proper pushforward along a proper
endomorphism of the stable-map stack, provided the small étale realizations of the two
resolution modules are pullback invariant. -/
theorem stableMapIndexChernCharacter_relabel_pushforward_of_inv
    (F : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (V : ModEt[schemeStack F.scheme])
    (hV : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack F.scheme]) V)
    (U : StableMapUniversalCurve F n β)
    (R : StableMapIndexResolution U (stableMapDMRealization_dm F n β).1 V)
    (r : StackOver.Hom (stableMapDMRealization F n β) (stableMapDMRealization F n β))
    (hrProper : IsProperMorphismDMStacks (stableMapDMRealization_dm F n β)
      (stableMapDMRealization_dm F n β) r)
    (hInvA : Nonempty (rationalSectionPullbackTarget r.left
      (stableMapDMRealization_dm F n β).1 (stableMapDMRealization_dm F n β).1
      (stackFiniteLocallyFree_toEtale R.EA) ≅
        stackFiniteLocallyFree_toEtale R.EA))
    (hInvB : Nonempty (rationalSectionPullbackTarget r.left
      (stableMapDMRealization_dm F n β).1 (stableMapDMRealization_dm F n β).1
      (stackFiniteLocallyFree_toEtale R.EB) ≅
        stackFiniteLocallyFree_toEtale R.EB))
    (k : ℕ) (m : ℤ) (α : rationalChowGroup (stableMapDMRealization F n β).X m) :
    chowProperPushforward ℂ (m - (k : ℤ)) (stableMapDMRealization_dm F n β)
        (stableMapDMRealization_dm F n β) r hrProper
        (stableMapIndexChernCharacter n β V hV k m α) =
      stableMapIndexChernCharacter n β V hV k m
        (chowProperPushforward ℂ m (stableMapDMRealization_dm F n β)
          (stableMapDMRealization_dm F n β) r hrProper α) := by
  classical
  let M := stableMapDMRealization F n β
  let hM := stableMapDMRealization_dm F n β
  rw [stableMapIndexChernCharacter_eq U V hV R k m]
  have hdm : ∀ (E : StackFiniteLocallyFreeModule M.X) (rE : ℕ)
      (hE : ∀ (x : M.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (E.pullback x).rank t = rE)
      (hInv : Nonempty (rationalSectionPullbackTarget r.left
        (stableMapDMRealization_dm F n β).1 (stableMapDMRealization_dm F n β).1
        (stackFiniteLocallyFree_toEtale E) ≅ stackFiniteLocallyFree_toEtale E)),
      chowProperPushforward ℂ (m - (k : ℤ)) hM hM r hrProper
          ((dmStackChernCharacter M hM).1 E rE hE k m α) =
        (dmStackChernCharacter M hM).1 E rE hE k m
          (chowProperPushforward ℂ m hM hM r hrProper α) := by
    intro E rE hE hInv
    let E' := stackFiniteLocallyFree_pullback r.left E
    have hE' : ∀ (x : M.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (E'.pullback x).rank t = rE :=
      stackFiniteLocallyFree_pullback_rank r.left E rE hE
    obtain ⟨eInv⟩ := hInv
    obtain ⟨ePull⟩ := stackFiniteLocallyFree_toEtale_pullback_iso r.left
      (stableMapDMRealization_dm F n β).1 (stableMapDMRealization_dm F n β).1 E
    let e : stackFiniteLocallyFree_toEtale E ≅ stackFiniteLocallyFree_toEtale E' :=
      eInv.symm ≪≫ ePull
    have hchar : (dmStackChernCharacter M hM).1 E rE hE k m =
        (dmStackChernCharacter M hM).1 E' rE hE' k m :=
      dmStackChernCharacter_eq_of_toEtale_iso M hM E E' rE hE hE' e k m
    conv_lhs => rw [hchar]
    rw [(dmStackChernCharacter_def M hM).1 E' rE hE' k m]
    rw [(dmStackChernCharacter_def M hM).1 E rE hE k m]
    exact chernPolynomialOperation_properPushforward hM hM r hrProper E rE hE
      (TauCeti.chernCharacterPolynomial rE k) k m α
  have hsub := congrArg₂ (· - ·)
    (hdm R.EA R.rankA R.rank_A hInvA) (hdm R.EB R.rankB R.rank_B hInvB)
  rw [R.chernCharacter_def k m]
  simpa only [LinearMap.sub_apply, map_sub] using hsub

end HodgeAtoms.Stack
