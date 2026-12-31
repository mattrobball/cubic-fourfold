module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_chern_character_total
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_character_total_commute
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_chern_character.api
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_chern_character_total.api
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution_chern_character.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])

variable {Y : SmoothProjectiveComplexVariety} {n : ℕ}
  {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}

/-- Two differences of linear endomorphisms commute when each term of the first commutes with
each term of the second. -/
private theorem sub_mul_sub_comm_of_commute {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (S₁ S₂ T₁ T₂ : Module.End R M) (h₁₁ : Commute S₁ T₁) (h₁₂ : Commute S₁ T₂)
    (h₂₁ : Commute S₂ T₁) (h₂₂ : Commute S₂ T₂) :
    (S₁ - S₂) * (T₁ - T₂) = (T₁ - T₂) * (S₁ - S₂) :=
  ((h₁₁.sub_right h₁₂).sub_left (h₂₁.sub_right h₂₂)).eq

/-- The total index operation of `V` is a difference of two total Chern character operations. -/
private theorem stableMapIndexChernCharacterTotal_eq_sub (V : ModEt[schemeStack Y.scheme])
    (hV : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.scheme]) V) :
    ∃ (E E' : StackFiniteLocallyFreeModule (stableMapDMRealization Y n β).X) (r r' : ℕ)
      (hE : ∀ (x : (stableMapDMRealization Y n β).X.toSchPseudofunctor.CoGrothendieck)
        (t : x.base), (E.pullback x).rank t = r)
      (hE' : ∀ (x : (stableMapDMRealization Y n β).X.toSchPseudofunctor.CoGrothendieck)
        (t : x.base), (E'.pullback x).rank t = r'),
      ∀ k : ℕ, ∃ S S' : Module.End ℚ
          (DirectSum ℤ fun m => rationalChowGroup (stableMapDMRealization Y n β).X m),
        stableMapIndexChernCharacterTotal n β V hV k = S - S' ∧
        (∀ m γ, S (DirectSum.lof ℚ ℤ
            (fun d => rationalChowGroup (stableMapDMRealization Y n β).X d) m γ) =
          DirectSum.lof ℚ ℤ (fun d => rationalChowGroup (stableMapDMRealization Y n β).X d)
            (m - (k : ℤ)) ((dmStackChernCharacter (stableMapDMRealization Y n β)
              (stableMapDMRealization_dm Y n β)).1 E r hE k m γ)) ∧
        ∀ m γ, S' (DirectSum.lof ℚ ℤ
            (fun d => rationalChowGroup (stableMapDMRealization Y n β).X d) m γ) =
          DirectSum.lof ℚ ℤ (fun d => rationalChowGroup (stableMapDMRealization Y n β).X d)
            (m - (k : ℤ)) ((dmStackChernCharacter (stableMapDMRealization Y n β)
              (stableMapDMRealization_dm Y n β)).1 E' r' hE' k m γ) := by
  obtain ⟨U, R, hR⟩ := stableMapIndexChernCharacter_exists_resolution (n := n) (β := β) V hV
  refine ⟨R.EA, R.EB, R.rankA, R.rankB, R.rank_A, R.rank_B, fun k => ?_⟩
  let S := DirectSum.toModule ℚ ℤ
    (DirectSum ℤ fun m => rationalChowGroup (stableMapDMRealization Y n β).X m) fun m =>
      (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup (stableMapDMRealization Y n β).X d)
        (m - (k : ℤ))).comp ((dmStackChernCharacter (stableMapDMRealization Y n β)
          (stableMapDMRealization_dm Y n β)).1 R.EA R.rankA R.rank_A k m)
  let S' := DirectSum.toModule ℚ ℤ
    (DirectSum ℤ fun m => rationalChowGroup (stableMapDMRealization Y n β).X m) fun m =>
      (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup (stableMapDMRealization Y n β).X d)
        (m - (k : ℤ))).comp ((dmStackChernCharacter (stableMapDMRealization Y n β)
          (stableMapDMRealization_dm Y n β)).1 R.EB R.rankB R.rank_B k m)
  have hS := fun (m : ℤ) (γ : rationalChowGroup (stableMapDMRealization Y n β).X m) =>
    show S (DirectSum.lof ℚ ℤ _ m γ) = _ from DirectSum.toModule_lof ℚ m γ
  have hS' := fun (m : ℤ) (γ : rationalChowGroup (stableMapDMRealization Y n β).X m) =>
    show S' (DirectSum.lof ℚ ℤ _ m γ) = _ from DirectSum.toModule_lof ℚ m γ
  refine ⟨S, S', ?_, hS, hS'⟩
  apply DirectSum.linearMap_ext
  intro m
  apply LinearMap.ext
  intro γ
  have h1 := stableMapIndexChernCharacterTotal_lof V hV k m γ
  have h2 := (hR k m).trans (R.chernCharacter_def k m)
  refine h1.trans ?_
  rw [h2, LinearMap.sub_apply, map_sub]
  exact (congrArg₂ (· - ·) (hS m γ) (hS' m γ)).symm

/-- The index operations of two finite locally free modules commute. -/
@[blueprint "stable_map_index_chern_character_total_commute"]
theorem stableMapIndexChernCharacterTotal_commute (V W : ModEt[schemeStack Y.scheme])
    (hV : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.scheme]) V)
    (hW : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.scheme]) W) (k l : ℕ) :
    stableMapIndexChernCharacterTotal n β V hV k * stableMapIndexChernCharacterTotal n β W hW l =
      stableMapIndexChernCharacterTotal n β W hW l *
        stableMapIndexChernCharacterTotal n β V hV k := by
  obtain ⟨E₁, E₂, r₁, r₂, h₁, h₂, hE⟩ := stableMapIndexChernCharacterTotal_eq_sub (n := n) (β := β) V hV
  obtain ⟨G₁, G₂, s₁, s₂, g₁, g₂, hG⟩ := stableMapIndexChernCharacterTotal_eq_sub (n := n) (β := β) W hW
  obtain ⟨S₁, S₂, hS, hS₁, hS₂⟩ := hE k
  obtain ⟨T₁, T₂, hT, hT₁, hT₂⟩ := hG l
  have hY := stableMapDMRealization_dm Y n β
  rw [hS, hT]
  exact sub_mul_sub_comm_of_commute S₁ S₂ T₁ T₂
    (dmStackChernCharacter_total_commute _ hY E₁ G₁ r₁ s₁ h₁ g₁ k l S₁ T₁ hS₁ hT₁)
    (dmStackChernCharacter_total_commute _ hY E₁ G₂ r₁ s₂ h₁ g₂ k l S₁ T₂ hS₁ hT₂)
    (dmStackChernCharacter_total_commute _ hY E₂ G₁ r₂ s₁ h₂ g₁ k l S₂ T₁ hS₂ hT₁)
    (dmStackChernCharacter_total_commute _ hY E₂ G₂ r₂ s₂ h₂ g₂ k l S₂ T₂ hS₂ hT₂)

end HodgeAtoms.Stack
