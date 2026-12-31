module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.field_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.ratfunc_frame_weight

public section
namespace HodgeAtoms
universe v

/-- A nonconstant orbit function determines one positive weight and a coefficient
valid simultaneously for every compatible pair of field embeddings. -/
theorem ratFunc_nonconstant_overlap_weight {K : Type*} [Field K] (f : RatFunc K)
    (hn : ∀ c, f ≠ RatFunc.C c) :
    ∃ (m : ℕ) (b : K), 0 < m ∧ b ≠ 0 ∧
      ∀ (L : Type v) [Field L] (l r : K →+* L) (t : L), t ≠ 0 →
        ∀ (i j : RatFunc K →+* RatFunc L),
          (∀ c : K, i (RatFunc.C c) = RatFunc.C (l c)) →
          i RatFunc.X = RatFunc.C t * RatFunc.X →
          (∀ c : K, j (RatFunc.C c) = RatFunc.C (r c)) →
          j RatFunc.X = RatFunc.X →
          i f = j f → l b * t ^ m = r b := by
  have hf : f ≠ 0 := by simpa using hn 0
  let g := if f.intDegree = 0 then f + RatFunc.C (-ratFuncLeadCoeff f) else f
  have hg : g ≠ 0 := by
    unfold g
    split
    · rw [map_neg, ← sub_eq_add_neg]
      exact sub_ne_zero.mpr (hn _)
    · exact hf
  have hd : g.intDegree ≠ 0 := by
    unfold g
    split
    · exact ratFunc_intDegree_add_neg_lead_ne_zero f ‹_› hn
    · assumption
  have hb := (ratFunc_frame_ratio_weight g hg (RingHom.id K) (RingHom.id K) 1 1
    one_ne_zero (RingHom.id _) (RingHom.id _) (fun _ => rfl)
    (by simp) (fun _ => rfl) rfl (by simp)).1
  have step (L : Type v) [Field L] (l r : K →+* L) (t : L) (ht : t ≠ 0)
      (i j : RatFunc K →+* RatFunc L)
      (hi : ∀ c : K, i (RatFunc.C c) = RatFunc.C (l c))
      (hx : i RatFunc.X = RatFunc.C t * RatFunc.X)
      (hj : ∀ c : K, j (RatFunc.C c) = RatFunc.C (r c))
      (hy : j RatFunc.X = RatFunc.X) (he : i f = j f) :
      l (ratFuncLeadCoeff g) * t ^ g.intDegree = r (ratFuncLeadCoeff g) := by
    have h : i g = j g := by
      unfold g
      split
      · rename_i h0
        have e := (ratFunc_frame_ratio_weight f hf l r t 1 ht i j hi hx hj hy
          (by simpa using he)).2
        rw [h0, zpow_zero, mul_one, mul_one] at e
        rw [map_add, map_add, he, hi, hj, map_neg l, map_neg r, e]
      · exact he
    simpa using (ratFunc_frame_ratio_weight g hg l r t 1 ht i j hi hx hj hy
      (by simpa using h)).2
  rcases lt_or_gt_of_ne hd with h | h
  · refine ⟨g.intDegree.natAbs, (ratFuncLeadCoeff g)⁻¹, Int.natAbs_pos.mpr hd,
      inv_ne_zero hb, ?_⟩
    intro L _ l r t ht i j hi hx hj hy he
    have e := step L l r t ht i j hi hx hj hy he
    rw [map_inv₀, map_inv₀, ← e, mul_inv, ← zpow_neg, ← zpow_natCast,
      Int.natCast_natAbs, abs_of_neg h]
  · refine ⟨g.intDegree.natAbs, ratFuncLeadCoeff g, Int.natAbs_pos.mpr hd, hb, ?_⟩
    intro L _ l r t ht i j hi hx hj hy he
    rw [← zpow_natCast, Int.natCast_natAbs, abs_of_pos h]
    exact step L l r t ht i j hi hx hj hy he

end HodgeAtoms
