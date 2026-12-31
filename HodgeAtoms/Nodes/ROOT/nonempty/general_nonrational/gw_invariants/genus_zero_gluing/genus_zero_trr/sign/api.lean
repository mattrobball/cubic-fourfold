module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.sign
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.sign
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card

public section

namespace HodgeAtoms

/-- Every insertion occurs exactly once in the two ordered blocks. -/
@[blueprint "HodgeAtoms.trrReorder_bijective"]
theorem trrReorder_bijective {s : ℕ} (I : Finset (Fin s)) :
    Function.Bijective (trrReorder I) := by
  suffices hs : Function.Surjective (trrReorder I) from
    ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
  have hi : I.card ≤ s := by simpa using Finset.card_le_univ I
  have hj : Iᶜ.card = s - I.card := by rw [Finset.card_compl, Fintype.card_fin]
  intro p
  obtain rfl | hp := eq_or_ne p 0
  · exact ⟨0, trrReorder_zero I⟩
  by_cases hb : p.val = 1
  · exact ⟨⟨I.card + 1, by omega⟩, (trrReorder_b I rfl).trans (Fin.ext hb.symm)⟩
  by_cases hc : p.val = 2
  · exact ⟨⟨I.card + 2, by omega⟩, (trrReorder_c I rfl).trans (Fin.ext hc.symm)⟩
  have hp0 : p.val ≠ 0 := fun h => hp (Fin.ext h)
  let t : Fin s := ⟨p.val - 3, by omega⟩
  have ht : 3 + t.val = p.val := by dsimp [t]; omega
  by_cases hm : t ∈ I
  · obtain ⟨k, hk⟩ := (I.orderIsoOfFin rfl).surjective ⟨t, hm⟩
    have he : I.orderEmbOfFin rfl k = t := congrArg Subtype.val hk
    refine ⟨⟨k.val + 1, by omega⟩, ?_⟩
    rw [trrReorder_Iblock I (by simp) (by simp)]
    apply Fin.ext
    change 3 + (I.orderEmbOfFin rfl _).val = p.val
    simpa only [Nat.add_sub_cancel, Fin.eta, he] using ht
  · obtain ⟨k, hk⟩ := (Iᶜ.orderIsoOfFin rfl).surjective ⟨t, Finset.mem_compl.mpr hm⟩
    have he : Iᶜ.orderEmbOfFin rfl k = t := congrArg Subtype.val hk
    refine ⟨⟨k.val + (I.card + 3), by omega⟩, ?_⟩
    rw [trrReorder_Jblock I (by simp)]
    apply Fin.ext
    change 3 + (Iᶜ.orderEmbOfFin rfl _).val = p.val
    simpa only [Nat.add_sub_cancel, Fin.eta, he] using ht

/-- The first degree is arbitrary since the first slot never participates in an inversion. -/
@[blueprint "HodgeAtoms.trrReorder_sign"]
theorem trrReorder_sign {s : ℕ} (I : Finset (Fin s)) (da db dc : ℕ) (d : Fin s → ℕ) :
    bulkKoszulSign (fun i => ((Fin.cons (α := fun _ => ℕ) da (Fin.cons (α := fun _ => ℕ) db (Fin.cons (α := fun _ => ℕ) dc d)) i : ℕ) : ℤ))
      (trrReorder I) =
    (-1 : ℤ) ^ (∑ i ∈ I, d i * (db + dc + ∑ j ∈ Iᶜ.filter (· < i), d j)) := by
  have hw (p : Fin (s + 3)) (hp : p ≠ 0) :
      ((Fin.cons (α := fun _ => ℕ) da (Fin.cons (α := fun _ => ℕ) db (Fin.cons (α := fun _ => ℕ) dc d)) p : ℕ) : ℤ) = trrWeight db dc d p := by
    cases p using Fin.cases with
    | zero => contradiction
    | succ p =>
      cases p using Fin.cases with
      | zero => simp only [Fin.cons_succ, Fin.cons_zero]; simp [trrWeight]
      | succ p =>
        cases p using Fin.cases with
        | zero => simp only [Fin.cons_succ, Fin.cons_zero]; simp [trrWeight, Nat.mod_eq_of_lt (show 2 < s + 3 by omega)]
        | succ p => simp only [Fin.cons_succ]; simp [trrWeight]
  rw [neg_one_zpow_node_exp_eq_bulkKoszulSign]
  unfold bulkKoszulSign
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases ha : trrReorder I a = 0
  · simp [ha]
  by_cases hb : trrReorder I b = 0
  · have hb0 : b = 0 := (trrReorder_bijective I).1 (hb.trans (trrReorder_zero I).symm)
    simp [hb0]
  simp only [hw _ ha, hw _ hb]

end HodgeAtoms
