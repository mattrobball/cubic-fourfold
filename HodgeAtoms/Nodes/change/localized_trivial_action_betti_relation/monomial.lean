module

public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.addCommGroupAdditiveCharacter
import HodgeAtoms.Nodes.«def».chow.virtual_localization.generic_cocharacter_coefficient_vanishing
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_relation.expand
import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.BigOperators.Finsupp.Basic

public noncomputable section

namespace HodgeAtoms.Stack

variable {r : ℕ}

def characterTowerMonomial (k : Fin r → ℕ) : EquivariantChowCoefficients.{0} r :=
  ∏ j : Fin r, equivariantChowCharacterGenerator (r := r)
    (Finsupp.single (ULift.up j.rev) 1) ^ k j

theorem characterMonomial_span {I : Type*} (s : Finset I)
    (c : I → EquivariantChowCoefficients.{0} r) :
    ∃ m : ℕ, ∀ i ∈ s, c i ∈ Submodule.span ℚ
      {x | ∃ k : Fin r → ℕ, (∀ j, k j ≤ m) ∧ x = characterTowerMonomial k} := by
  classical
  let B := (characterLatticeBasis.{0} r).symmetricAlgebra
  let t := s.biUnion fun i => (B.repr (c i)).support
  let e : Fin r ≃ ULift.{0} (Fin r) := Fin.revPerm.trans Equiv.ulift.symm
  let m := t.sup fun a => Finset.univ.sup fun j => a (e j)
  refine ⟨m, ?_⟩
  intro i hi
  rw [← B.linearCombination_repr (c i), Finsupp.linearCombination_apply]
  unfold Finsupp.sum
  apply Submodule.sum_mem
  intro a ha
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨fun j => a (e j), fun j => ?_, ?_⟩
  · have ht : a ∈ t := Finset.mem_biUnion.mpr ⟨i, hi, ha⟩
    exact (Finset.le_sup (f := fun j => a (e j)) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun b => Finset.univ.sup fun l => b (e l)) ht)
  · dsimp only [B]
    rw [symmetricAlgebra_basis_eq_prod, Finsupp.prod_fintype _ _ (by intros; exact pow_zero _)]
    rw [← Equiv.prod_comp e]
    unfold characterTowerMonomial
    exact Finset.prod_congr rfl fun j _ => by
      have h := characterGenerator_eq_sum (r := r) (Finsupp.single (e j) 1)
      rw [Finsupp.sum_single_index, Int.cast_one, one_smul] at h
      · exact congrArg (fun t : EquivariantChowCoefficients.{0} r => t ^ a (e j)) h.symm
      · simp

theorem characterTowerMonomial_zero :
    characterTowerMonomial (fun _ : Fin r => 0) = 1 := by
  simp [characterTowerMonomial]

theorem characterTowerMonomial_update (k : Fin r → ℕ) (j : Fin r) :
    characterTowerMonomial (Function.update k j (k j + 1)) =
      equivariantChowCharacterGenerator (r := r) (Finsupp.single (ULift.up j.rev) 1) *
        characterTowerMonomial k := by
  let g := fun i : Fin r => equivariantChowCharacterGenerator (r := r)
    (Finsupp.single (ULift.up i.rev) 1)
  let l := Function.update k j (k j + 1)
  have h : ∏ i ∈ Finset.univ.erase j, g i ^ l i =
      ∏ i ∈ Finset.univ.erase j, g i ^ k i :=
    Finset.prod_congr rfl fun i hi => by rw [show l i = k i from
      Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _]
  change (∏ i, g i ^ l i) = g j * ∏ i, g i ^ k i
  rw [← Finset.mul_prod_erase Finset.univ (fun i => g i ^ l i) (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun i => g i ^ k i) (Finset.mem_univ j),
    h, show l j = k j + 1 from Function.update_self _ _ _, pow_succ', mul_assoc]

end HodgeAtoms.Stack
