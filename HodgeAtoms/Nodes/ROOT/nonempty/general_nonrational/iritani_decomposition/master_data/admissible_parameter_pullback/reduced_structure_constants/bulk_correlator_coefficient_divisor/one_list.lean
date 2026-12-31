module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.reduced_structure_constants.bulk_correlator_coefficient_divisor.interleavings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.reduced_structure_constants.bulk_correlator_coefficient_divisor.interleavings.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.reduced_structure_constants.bulk_correlator_coefficient_divisor.one_list_signs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkProfile.apply.api
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Card

public section

open scoped Classical

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- Deleting one entry lying in `S` does not change the cardinality of the filtered
complement of `S`. -/
theorem card_filter_notMem_succAbove {J : Type*} [Fintype J] [LinearOrder J]
    (S : Finset J) {m : ℕ} (ℓ : Fin (m + 1) → J) (a : Fin (m + 1)) (ha : ℓ a ∈ S) :
    (Finset.univ.filter (fun i : Fin m => ℓ (a.succAbove i) ∉ S)).card =
      (Finset.univ.filter (fun x : Fin (m + 1) => ℓ x ∉ S)).card := by
  classical
  refine Finset.card_bij (fun i _ => a.succAbove i) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, hi.2⟩
  · intro i₁ _ i₂ _ h
    exact Fin.succAbove_right_injective h
  · intro x hx
    rw [Finset.mem_filter] at hx
    have hxa : x ≠ a := by
      intro h
      exact hx.2 (h ▸ ha)
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hxa
    refine ⟨i, ?_, hi⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hi]
    exact hx.2

/-- Deleting one entry in `S` commutes with restricting a tuple to the complement of `S`. -/
theorem restrictTupleAt_succAbove_eq {J : Type*} [Fintype J] [LinearOrder J]
    (S : Finset J) {m : ℕ} (ℓ : Fin (m + 1) → J) (a : Fin (m + 1)) (ha : ℓ a ∈ S)
    {mred : ℕ}
    (hcard : (Finset.univ.filter (fun x : Fin (m + 1) => ℓ x ∉ S)).card = mred)
    (hcard' : (Finset.univ.filter (fun i : Fin m => ℓ (a.succAbove i) ∉ S)).card = mred) :
    restrictTupleAt S (fun i : Fin m => ℓ (a.succAbove i)) hcard' =
      restrictTupleAt S ℓ hcard := by
  classical
  let A : Finset (Fin (m + 1)) :=
    Finset.univ.filter (fun x : Fin (m + 1) => ℓ x ∉ S)
  let A' : Finset (Fin m) :=
    Finset.univ.filter (fun i : Fin m => ℓ (a.succAbove i) ∉ S)
  have hA : A.card = mred := hcard
  have hA' : A'.card = mred := hcard'
  have hmem : ∀ i : Fin mred, a.succAbove (A'.orderEmbOfFin hA' i) ∈ A := by
    intro i
    have hi := Finset.orderEmbOfFin_mem A' hA' i
    have hnot : ℓ (a.succAbove (A'.orderEmbOfFin hA' i)) ∉ S :=
      (Finset.mem_filter.mp hi).2
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hnot
  have hfun : (fun i : Fin mred => a.succAbove (A'.orderEmbOfFin hA' i)) =
      A.orderEmbOfFin hA := by
    apply Finset.orderEmbOfFin_unique hA
    · exact hmem
    · exact (Fin.strictMono_succAbove a).comp (A'.orderEmbOfFin hA').strictMono
  funext i
  have hL : restrictTupleAt S (fun i : Fin m => ℓ (a.succAbove i)) hcard' i =
      ℓ (a.succAbove (A'.orderEmbOfFin hA' i)) := by
    rw [restrictTupleAt_apply]
  have hR : restrictTupleAt S ℓ hcard i = ℓ (A.orderEmbOfFin hA i) := by
    rw [restrictTupleAt_apply]
  rw [hL, hR]
  exact congrArg ℓ (congrFun hfun i)

/-- For a single list, deleting all divisor insertions multiplies the signed weight by
the product of the pairings of those insertions. -/
theorem one_list_divisor_factor
    {J : Type*} [Fintype J] [LinearOrder J]
    (deg : J → ℕ) (i j k : J) (S : Finset J)
    (hSeven : ∀ t ∈ S, Even (deg t))
    (Ac : (m : ℕ) → (Fin m → J) → ℂ)
    (pairing : J → ℂ)
    (hAc_div : ∀ {m : ℕ} (ℓ : Fin (m + 1) → J) (a : Fin (m + 1)),
      ℓ a ∈ S → Ac (m + 1) ℓ = pairing (ℓ a) * Ac m (fun i => ℓ (a.succAbove i)))
    {m0 m0red : ℕ} (ℓ : Fin m0 → J) (I : J → ℕ)
    (hℓ : bulkProfile ℓ = I)
    (hcard : (Finset.univ.filter (fun x : Fin m0 => ℓ x ∉ S)).card = m0red) :
    let w : J → ℤ := fun t => (deg t : ℤ)
    let epsExp : (len : ℕ) → (Fin len → J) → ℕ := fun len x =>
      ∑ a : Fin len, deg (x a) * (deg i + deg j + deg k +
        ∑ b ∈ Finset.univ.filter (· < a), deg (x b))
    let weight : (len : ℕ) → (Fin len → J) → ℂ := fun len x =>
      ((((-1 : ℤˣ) ^ epsExp len x : ℤˣ) : ℤ) : ℂ) *
        (bulkKoszulSign w x : ℂ) * Ac len x
    weight m0 ℓ = weight m0red (restrictTupleAt S ℓ hcard) * ∏ t ∈ S, pairing t ^ I t := by
  intro w epsExp weight
  classical
  have hmain : ∀ (kk : ℕ) (n nred : ℕ) (ℓ : Fin n → J) (I : J → ℕ)
      (hℓ : bulkProfile ℓ = I)
      (hcard : (Finset.univ.filter (fun x : Fin n => ℓ x ∉ S)).card = nred)
      (hk : (∑ t ∈ S, I t) = kk),
      weight n ℓ = weight nred (restrictTupleAt S ℓ hcard) * ∏ t ∈ S, pairing t ^ I t := by
    intro kk
    induction kk using Nat.strong_induction_on with
    | ind kk ih =>
      intro n nred ℓ I hℓ hcard hk
      by_cases hk0 : kk = 0
      · -- No divisor entries remain.
        have hsum0 : (∑ t ∈ S, I t) = 0 := by omega
        have hI0 : ∀ t ∈ S, I t = 0 := by
          intro t ht
          have := Finset.single_le_sum (s := S) (f := I)
            (fun u _ => Nat.zero_le (I u)) ht
          omega
        have hnotS : ∀ a : Fin n, ℓ a ∉ S := by
          intro a haS
          have hpos : 0 < I (ℓ a) := by
            rw [← hℓ, bulkProfile_apply]
            exact Finset.card_pos.mpr ⟨a, by simp⟩
          have hle := Finset.single_le_sum (s := S) (f := I)
            (fun u _ => Nat.zero_le (I u)) haS
          omega
        have hAuniv : Finset.univ.filter (fun x : Fin n => ℓ x ∉ S) = Finset.univ := by
          ext a
          simp [hnotS a]
        have hmred : nred = n := by
          have := hcard
          rw [hAuniv, Finset.card_univ, Fintype.card_fin] at this
          omega
        cases hmred
        have hred : restrictTupleAt S ℓ hcard = ℓ := by
          funext a
          have hA_mem : ∀ x : Fin n, x ∈
              Finset.univ.filter (fun x : Fin n => ℓ x ∉ S) := by
            intro x
            simp [hnotS x]
          have hfun : (fun x : Fin n => x) =
              (Finset.univ.filter (fun x : Fin n => ℓ x ∉ S)).orderEmbOfFin hcard := by
            apply Finset.orderEmbOfFin_unique hcard
            · exact hA_mem
            · exact strictMono_id
          have hi : a = (Finset.univ.filter (fun x : Fin n => ℓ x ∉ S)).orderEmbOfFin
              hcard a := congrFun hfun a
          rw [restrictTupleAt_apply]
          rw [← hi]
        have hprod : ∏ t ∈ S, pairing t ^ I t = 1 := by
          refine Finset.prod_eq_one fun t ht => ?_
          rw [hI0 t ht, pow_zero]
        rw [hred, hprod, mul_one]
      · -- Pick a divisor insertion.
        have hkpos : 0 < ∑ t ∈ S, I t := by omega
        obtain ⟨t, htS, htpos⟩ : ∃ t ∈ S, 0 < I t := by
          by_contra h
          have hzero : ∀ t ∈ S, I t = 0 := by
            intro t ht
            by_contra hne
            exact h ⟨t, ht, Nat.pos_of_ne_zero hne⟩
          have : ∑ t ∈ S, I t = 0 := Finset.sum_eq_zero hzero
          omega
        have hcount : 0 < (Finset.univ.filter (fun a : Fin n => ℓ a = t)).card := by
          have hprof : bulkProfile ℓ t = I t := by rw [hℓ]
          rw [bulkProfile_apply] at hprof
          omega
        obtain ⟨a, ha_mem⟩ := Finset.card_pos.mp hcount
        have ha : ℓ a = t := (Finset.mem_filter.mp ha_mem).2
        cases n with
        | zero =>
          simp at hcount
        | succ m1 =>
          let ℓ' : Fin m1 → J := fun x => ℓ (a.succAbove x)
          let I' : J → ℕ := fun j => if j = t then I j - 1 else I j
          have hprofile_split : ∀ j : J, bulkProfile ℓ' j + (if t = j then 1 else 0) =
              I j := by
            intro j
            have hsplit : bulkProfile ℓ j =
                (if ℓ a = j then 1 else 0) + bulkProfile ℓ' j := by
              rw [bulkProfile_apply, bulkProfile_apply]
              have hcard1 : (Finset.univ.filter (fun x : Fin (m1 + 1) => ℓ x = j)).card =
                  ∑ x : Fin (m1 + 1), if ℓ x = j then (1 : ℕ) else 0 :=
                Finset.card_filter _ _
              have hcard2 : (Finset.univ.filter (fun x : Fin m1 => ℓ' x = j)).card =
                  ∑ x : Fin m1, if ℓ' x = j then (1 : ℕ) else 0 :=
                Finset.card_filter _ _
              rw [hcard1, hcard2]
              rw [Fin.sum_univ_succAbove
                (fun x : Fin (m1 + 1) => if ℓ x = j then (1 : ℕ) else 0) a]
            have hI := congrFun hℓ j
            rw [← hI, hsplit, ha, add_comm]
          have hℓ' : bulkProfile ℓ' = I' := by
            funext j
            have hsp := hprofile_split j
            by_cases hjt : j = t
            · subst hjt
              simp [I']
              have hsp' : bulkProfile ℓ' j + 1 = I j := by simpa using hsp
              omega
            · simp only [I', if_neg hjt]
              have hjt' : t ≠ j := Ne.symm hjt
              simpa [hjt, hjt'] using hsp
          have hI'_sum : (∑ j ∈ S, I' j) = kk - 1 := by
            have hsum_split : (∑ j ∈ S, I j) = I t + ∑ j ∈ S.erase t, I j :=
              (Finset.add_sum_erase S I htS).symm
            have hsum_split' : (∑ j ∈ S, I' j) = I' t + ∑ j ∈ S.erase t, I' j :=
              (Finset.add_sum_erase S I' htS).symm
            have herase : ∑ j ∈ S.erase t, I' j = ∑ j ∈ S.erase t, I j := by
              refine Finset.sum_congr rfl fun j hj => ?_
              have hjt : j ≠ t := (Finset.mem_erase.mp hj).1
              simp only [I', if_neg hjt]
            have htI' : I' t = I t - 1 := by simp [I']
            have hfull : I t + ∑ j ∈ S.erase t, I j = kk := by
              rw [← hsum_split, hk]
            rw [hsum_split', herase, htI']
            omega
          have hcard' : (Finset.univ.filter (fun x : Fin m1 => ℓ' x ∉ S)).card = nred := by
            rw [show (Finset.univ.filter (fun x : Fin m1 => ℓ' x ∉ S)) =
              (Finset.univ.filter (fun i : Fin m1 => ℓ (a.succAbove i) ∉ S)) from rfl]
            rw [card_filter_notMem_succAbove S ℓ a (by rwa [ha])]
            exact hcard
          have hred_eq : restrictTupleAt S ℓ' hcard' = restrictTupleAt S ℓ hcard := by
            exact restrictTupleAt_succAbove_eq S ℓ a (by rwa [ha]) hcard hcard'
          have hAc_l : Ac (m1 + 1) ℓ = pairing t * Ac m1 ℓ' := by
            have h := hAc_div ℓ a (by rwa [ha])
            rw [ha] at h
            exact h
          have hEvenL : Even (w (ℓ a)) := by
            dsimp only [w]
            have he := hSeven (ℓ a) (by rwa [ha])
            rcases he with ⟨r, hr⟩
            exact ⟨(r : ℤ), by omega⟩
          have hKsign : bulkKoszulSign w ℓ = bulkKoszulSign w ℓ' :=
            bulkKoszulSign_delete_even w ℓ a hEvenL
          have hEvenNat : Even (deg (ℓ a)) := hSeven (ℓ a) (by rwa [ha])
          have hEsign : ((-1 : ℤˣ) ^ epsExp (m1 + 1) ℓ : ℤˣ) =
              ((-1 : ℤˣ) ^ epsExp m1 ℓ' : ℤˣ) := by
            dsimp only [epsExp]
            exact eps_delete_even deg i j k ℓ a hEvenNat
          have hleft : weight (m1 + 1) ℓ = pairing t * weight m1 ℓ' := by
            dsimp only [weight]
            rw [hEsign, hKsign, hAc_l]
            ring
          have ih' := ih (kk - 1) (by omega) m1 nred ℓ' I' hℓ' hcard' hI'_sum
          rw [hleft, ih', hred_eq]
          have hIt : I t = I' t + 1 := by
            have h' := congrFun hℓ' t
            have hsp := hprofile_split t
            rw [h'] at hsp
            simpa using hsp.symm
          have hprod_update : pairing t * (∏ j ∈ S, pairing j ^ I' j) =
              ∏ j ∈ S, pairing j ^ I j := by
            calc pairing t * (∏ j ∈ S, pairing j ^ I' j)
                = pairing t * (pairing t ^ I' t *
                    ∏ j ∈ S.erase t, pairing j ^ I' j) := by
                    rw [Finset.mul_prod_erase S (fun j => pairing j ^ I' j) htS]
              _ = (pairing t * pairing t ^ I' t) *
                    ∏ j ∈ S.erase t, pairing j ^ I' j := by ring
              _ = pairing t ^ I t * ∏ j ∈ S.erase t, pairing j ^ I' j := by
                    rw [mul_comm (pairing t), ← pow_succ, ← hIt]
              _ = pairing t ^ I t * ∏ j ∈ S.erase t, pairing j ^ I j := by
                    congr 1
                    refine Finset.prod_congr rfl fun j hj => ?_
                    have hjt : j ≠ t := (Finset.mem_erase.mp hj).1
                    simp only [I', if_neg hjt]
              _ = ∏ j ∈ S, pairing j ^ I j :=
                    Finset.mul_prod_erase S (fun j => pairing j ^ I j) htS
          calc pairing t * (weight nred (restrictTupleAt S ℓ hcard) *
                ∏ j ∈ S, pairing j ^ I' j)
              = weight nred (restrictTupleAt S ℓ hcard) *
                  (pairing t * ∏ j ∈ S, pairing j ^ I' j) := by ring
            _ = weight nred (restrictTupleAt S ℓ hcard) *
                  ∏ j ∈ S, pairing j ^ I j := by rw [hprod_update]
  have hcard0 : (Finset.univ.filter (fun x : Fin m0 => ℓ x ∉ S)).card = m0red := hcard
  have := hmain (∑ t ∈ S, I t) m0 m0red ℓ I hℓ hcard0 rfl
  simpa using this

end HodgeAtoms
