module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.BoxIntegral.Box.Basic

public section

open Set Metric

namespace HodgeAtoms

/-- For standard dyadic cubes, if two distinct cube interiors intersect, the parent
of one of the cubes is contained in the other cube. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.finite_simplicial_retract.manifold_enr.topological_manifold_enr.compact_lc_retraction.shrinking_cw_decomposition.variable_scale_whitney_cover.whitney_cube_core.pointwise_selection.maximal_admissible_disjoint.dyadic_parent_overlap"]
theorem whitney_dyadic_parent_overlap
    (n : ℕ) (hn : 0 < n)
    (B : (ℤ × (Fin n → ℤ)) → BoxIntegral.Box (Fin n))
    (hLower : ∀ p j, (B p).lower j = (p.2 j : ℝ) * (2 : ℝ) ^ p.1)
    (hUpper : ∀ p j, (B p).upper j = ((p.2 j : ℝ) + 1) * (2 : ℝ) ^ p.1) :
    let D : (ℤ × (Fin n → ℤ)) → Set (EuclideanSpace ℝ (Fin n)) :=
      fun p => WithLp.ofLp ⁻¹' BoxIntegral.Box.Icc (B p)
    let parent : (ℤ × (Fin n → ℤ)) → (ℤ × (Fin n → ℤ)) :=
      fun p => (p.1 + 1, fun j => p.2 j / 2)
    ∀ p q, p ≠ q → (interior (D p) ∩ interior (D q)).Nonempty →
      D (parent p) ⊆ D q ∨ D (parent q) ⊆ D p := by
  classical
  intro D parent p q hp hne
  have hn' : 0 < n := hn
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) :=
    PiLp.homeomorph 2 (fun _ : Fin n => ℝ)
  have hinterior (r : ℤ × (Fin n → ℤ)) :
      interior (D r) = (fun x : EuclideanSpace ℝ (Fin n) => x.ofLp) ⁻¹'
        Set.pi Set.univ (fun j => Set.Ioo ((B r).lower j) ((B r).upper j)) := by
    change interior (e ⁻¹' BoxIntegral.Box.Icc (B r)) = _
    rw [← e.preimage_interior, BoxIntegral.Box.Icc_eq_pi,
      interior_pi_set Set.finite_univ]
    simp only [interior_Icc]
    rfl
  have hpow (k : ℤ) : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    ring
  have hnest (u v : ℤ × (Fin n → ℤ)) (huv : u.1 < v.1)
      (hint : (interior (D u) ∩ interior (D v)).Nonempty) :
      D (parent u) ⊆ D v := by
    rcases hint with ⟨x, hx⟩
    have hxu : x ∈ interior (D u) := hx.1
    have hxv : x ∈ interior (D v) := hx.2
    rw [hinterior u] at hxu
    rw [hinterior v] at hxv
    change x.ofLp ∈ Set.pi Set.univ (fun j => Set.Ioo ((B u).lower j) ((B u).upper j)) at hxu
    change x.ofLp ∈ Set.pi Set.univ (fun j => Set.Ioo ((B v).lower j) ((B v).upper j)) at hxv
    intro y hy
    change (B (parent u)).lower ≤ y.ofLp ∧ y.ofLp ≤ (B (parent u)).upper at hy
    change (B v).lower ≤ y.ofLp ∧ y.ofLp ≤ (B v).upper
    constructor
    · intro j
      let d : ℕ := (v.1 - u.1).toNat
      have hdiff : v.1 - u.1 = (d : ℤ) := by
        dsimp [d]
        exact (Int.toNat_of_nonneg (sub_nonneg.mpr (le_of_lt huv))).symm
      have hdpos : 0 < d := by
        have : (0 : ℤ) < (d : ℤ) := by rw [← hdiff]; omega
        exact_mod_cast this
      have hscale : 0 < (2 : ℝ) ^ u.1 := zpow_pos (by norm_num) _
      have hratio : (2 : ℝ) ^ v.1 = (2 : ℝ) ^ u.1 * (2 : ℝ) ^ d := by
        have hv : v.1 = u.1 + (d : ℤ) := by omega
        rw [hv, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
      have hleft : (v.2 j : ℝ) * (2 : ℝ) ^ d < (u.2 j : ℝ) + 1 := by
        have h := (hxv j (Set.mem_univ j)).1.trans
          ((hxu j (Set.mem_univ j)).2)
        rw [hLower v j, hUpper u j, hratio] at h
        have hc : ((v.2 j : ℝ) * (2 : ℝ) ^ d) * (2 : ℝ) ^ u.1 <
            ((u.2 j : ℝ) + 1) * (2 : ℝ) ^ u.1 := by nlinarith [h]
        exact lt_of_mul_lt_mul_right (by simpa [mul_assoc] using hc) hscale.le
      have hright : (u.2 j : ℝ) < ((v.2 j : ℝ) + 1) * (2 : ℝ) ^ d := by
        have h := (hxu j (Set.mem_univ j)).1.trans
          ((hxv j (Set.mem_univ j)).2)
        rw [hLower u j, hUpper v j, hratio] at h
        have hc : ((u.2 j : ℝ) * (2 : ℝ) ^ u.1) <
            (((v.2 j : ℝ) + 1) * (2 : ℝ) ^ d) * (2 : ℝ) ^ u.1 := by
          nlinarith [h]
        exact lt_of_mul_lt_mul_right (by simpa [mul_assoc] using hc) hscale.le
      have hleftZ : v.2 j * (2 ^ d : ℤ) ≤ u.2 j := by
        have hcast : (v.2 j * (2 ^ d : ℤ) : ℝ) < (u.2 j : ℝ) + 1 := by exact_mod_cast hleft
        have hi : v.2 j * (2 ^ d : ℤ) < u.2 j + 1 := by exact_mod_cast hcast
        omega
      have hrightZ : u.2 j + 1 ≤ (v.2 j + 1) * (2 ^ d : ℤ) := by
        have hcast : (u.2 j : ℝ) < ((v.2 j + 1) * (2 ^ d : ℤ) : ℝ) := by exact_mod_cast hright
        have hi : u.2 j < (v.2 j + 1) * (2 ^ d : ℤ) := by exact_mod_cast hcast
        omega
      obtain ⟨r, hr⟩ : ∃ r : ℤ, (2 ^ d : ℤ) = 2 * r := by
        refine ⟨(2 ^ (d - 1) : ℕ), ?_⟩
        have hd : d - 1 + 1 = d := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hdpos.ne')
        rw [← hd, pow_succ]
        push_cast
        ring
      have hleftEven : 2 * (v.2 j * r) ≤ u.2 j := by
        rw [hr] at hleftZ
        nlinarith [hleftZ]
      have hrightEven : u.2 j + 1 ≤ 2 * ((v.2 j + 1) * r) := by
        rw [hr] at hrightZ
        nlinarith [hrightZ]
      have hparLow : v.2 j * (2 ^ d : ℤ) ≤ 2 * (u.2 j / 2) := by
        rw [hr]
        calc
          v.2 j * (2 * r) = 2 * (v.2 j * r) := by ring
          _ ≤ 2 * (u.2 j / 2) := by omega
      have hparUp : 2 * (u.2 j / 2) + 2 ≤ (v.2 j + 1) * (2 ^ d : ℤ) := by
        rw [hr]
        have hu : u.2 j / 2 + 1 ≤ (v.2 j + 1) * r := by omega
        calc
          2 * (u.2 j / 2) + 2 = 2 * (u.2 j / 2 + 1) := by ring
          _ ≤ 2 * ((v.2 j + 1) * r) := by omega
          _ = (v.2 j + 1) * (2 * r) := by ring
      have hparpow : (2 : ℝ) ^ (u.1 + 1) = 2 * (2 : ℝ) ^ u.1 := hpow u.1
      have hparLowR : (v.2 j : ℝ) * (2 : ℝ) ^ d ≤ (2 * (u.2 j / 2 : ℤ) : ℝ) := by
        exact_mod_cast hparLow
      have hmul := mul_le_mul_of_nonneg_right hparLowR hscale.le
      calc
        (B v).lower j = (v.2 j : ℝ) * (2 : ℝ) ^ v.1 := hLower v j
        _ = ((v.2 j : ℝ) * (2 : ℝ) ^ d) * (2 : ℝ) ^ u.1 := by rw [hratio]; ring
        _ ≤ (2 * (u.2 j / 2 : ℤ)) * (2 : ℝ) ^ u.1 := hmul
        _ = (B (parent u)).lower j := by rw [hLower]; dsimp [parent]; rw [hparpow]; ring
        _ ≤ y.ofLp j := hy.1 j
    · intro j
      let d : ℕ := (v.1 - u.1).toNat
      have hdiff : v.1 - u.1 = (d : ℤ) := by
        dsimp [d]
        exact (Int.toNat_of_nonneg (sub_nonneg.mpr (le_of_lt huv))).symm
      have hdpos : 0 < d := by
        have : (0 : ℤ) < (d : ℤ) := by rw [← hdiff]; omega
        exact_mod_cast this
      have hscale : 0 < (2 : ℝ) ^ u.1 := zpow_pos (by norm_num) _
      have hratio : (2 : ℝ) ^ v.1 = (2 : ℝ) ^ u.1 * (2 : ℝ) ^ d := by
        have hv : v.1 = u.1 + (d : ℤ) := by omega
        rw [hv, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
      have hleft : (v.2 j : ℝ) * (2 : ℝ) ^ d < (u.2 j : ℝ) + 1 := by
        have h := (hxv j (Set.mem_univ j)).1.trans
          ((hxu j (Set.mem_univ j)).2)
        rw [hLower v j, hUpper u j, hratio] at h
        have hc : ((v.2 j : ℝ) * (2 : ℝ) ^ d) * (2 : ℝ) ^ u.1 <
            ((u.2 j : ℝ) + 1) * (2 : ℝ) ^ u.1 := by nlinarith [h]
        exact lt_of_mul_lt_mul_right (by simpa [mul_assoc] using hc) hscale.le
      have hright : (u.2 j : ℝ) < ((v.2 j : ℝ) + 1) * (2 : ℝ) ^ d := by
        have h := (hxu j (Set.mem_univ j)).1.trans
          ((hxv j (Set.mem_univ j)).2)
        rw [hLower u j, hUpper v j, hratio] at h
        have hc : ((u.2 j : ℝ) * (2 : ℝ) ^ u.1) <
            (((v.2 j : ℝ) + 1) * (2 : ℝ) ^ d) * (2 : ℝ) ^ u.1 := by nlinarith [h]
        exact lt_of_mul_lt_mul_right (by simpa [mul_assoc] using hc) hscale.le
      have hleftZ : v.2 j * (2 ^ d : ℤ) ≤ u.2 j := by
        have hcast : (v.2 j * (2 ^ d : ℤ) : ℝ) < (u.2 j : ℝ) + 1 := by exact_mod_cast hleft
        have hi : v.2 j * (2 ^ d : ℤ) < u.2 j + 1 := by exact_mod_cast hcast
        omega
      have hrightZ : u.2 j + 1 ≤ (v.2 j + 1) * (2 ^ d : ℤ) := by
        have hcast : (u.2 j : ℝ) < ((v.2 j + 1) * (2 ^ d : ℤ) : ℝ) := by exact_mod_cast hright
        have hi : u.2 j < (v.2 j + 1) * (2 ^ d : ℤ) := by exact_mod_cast hcast
        omega
      obtain ⟨r, hr⟩ : ∃ r : ℤ, (2 ^ d : ℤ) = 2 * r := by
        refine ⟨(2 ^ (d - 1) : ℕ), ?_⟩
        have hd : d - 1 + 1 = d := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hdpos.ne')
        rw [← hd, pow_succ]
        push_cast
        ring
      have hrightEven : u.2 j + 1 ≤ 2 * ((v.2 j + 1) * r) := by
        rw [hr] at hrightZ
        nlinarith [hrightZ]
      have hparUp : 2 * (u.2 j / 2) + 2 ≤ (v.2 j + 1) * (2 ^ d : ℤ) := by
        rw [hr]
        have hu : u.2 j / 2 + 1 ≤ (v.2 j + 1) * r := by omega
        calc
          2 * (u.2 j / 2) + 2 = 2 * (u.2 j / 2 + 1) := by ring
          _ ≤ 2 * ((v.2 j + 1) * r) := by omega
          _ = (v.2 j + 1) * (2 * r) := by ring
      have hparpow : (2 : ℝ) ^ (u.1 + 1) = 2 * (2 : ℝ) ^ u.1 := hpow u.1
      have hparUpR : ((2 * (u.2 j / 2) + 2 : ℤ) : ℝ) ≤ (((v.2 j + 1) * (2 ^ d : ℤ)) : ℝ) := by exact_mod_cast hparUp
      have hmul := mul_le_mul_of_nonneg_right hparUpR hscale.le
      calc
        y.ofLp j ≤ (B (parent u)).upper j := hy.2 j
        _ = ((2 * (u.2 j / 2) + 2 : ℤ) : ℝ) * (2 : ℝ) ^ u.1 := by rw [hUpper]; dsimp [parent]; rw [hparpow]; push_cast; ring
        _ ≤ ((v.2 j + 1 : ℤ) : ℝ) * (2 : ℝ) ^ d * (2 : ℝ) ^ u.1 := by
          convert hmul using 1; push_cast; ring
        _ = (B v).upper j := by rw [hUpper v j, hratio]; push_cast; ring
  rcases p with ⟨kp, ap⟩
  rcases q with ⟨kq, aq⟩
  by_cases hlt : kp < kq
  · exact Or.inl (hnest (kp, ap) (kq, aq) hlt hne)
  · by_cases hgt : kq < kp
    · exact Or.inr (hnest (kq, aq) (kp, ap) hgt (by rcases hne with ⟨x, hx⟩; exact ⟨x, ⟨hx.2, hx.1⟩⟩))
    · have hkeq : kp = kq := by omega
      have hfun : ap = aq := by
        funext j
        rcases hne with ⟨x, hx⟩
        have hxp : x ∈ interior (D (kp, ap)) := hx.1
        have hxq : x ∈ interior (D (kq, aq)) := hx.2
        rw [hinterior (kp, ap)] at hxp
        rw [hinterior (kq, aq)] at hxq
        change x.ofLp ∈ Set.pi Set.univ (fun i => Set.Ioo ((B (kp, ap)).lower i) ((B (kp, ap)).upper i)) at hxp
        change x.ofLp ∈ Set.pi Set.univ (fun i => Set.Ioo ((B (kq, aq)).lower i) ((B (kq, aq)).upper i)) at hxq
        have hscale : 0 < (2 : ℝ) ^ kp := zpow_pos (by norm_num) _
        have hcross1 : (B (kp, ap)).lower j < (B (kq, aq)).upper j :=
          (hxp j (Set.mem_univ j)).1.trans (hxq j (Set.mem_univ j)).2
        have hcross1' : (ap j : ℝ) * (2 : ℝ) ^ kp < ((aq j : ℝ) + 1) * (2 : ℝ) ^ kp := by
          simpa [hkeq, hLower, hUpper] using hcross1
        have hcross2 : (B (kq, aq)).lower j < (B (kp, ap)).upper j :=
          (hxq j (Set.mem_univ j)).1.trans (hxp j (Set.mem_univ j)).2
        have hcross2' : (aq j : ℝ) * (2 : ℝ) ^ kp < ((ap j : ℝ) + 1) * (2 : ℝ) ^ kp := by
          simpa [hkeq, hLower, hUpper] using hcross2
        have hab1 : ap j < aq j + 1 := by
          have h := lt_of_mul_lt_mul_right hcross1'
            (zpow_pos (by norm_num : (0 : ℝ) < 2) kp).le
          exact_mod_cast h
        have hab2 : aq j < ap j + 1 := by
          have h := lt_of_mul_lt_mul_right hcross2'
            (zpow_pos (by norm_num : (0 : ℝ) < 2) kp).le
          exact_mod_cast h
        omega
      exact False.elim (hp (by simp [hkeq, hfun]))

end HodgeAtoms
