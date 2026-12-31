module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile
public import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.omitted_face_multiplicity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.profile_of_relation
import Mathlib.Tactic.Linarith

/-!
# The π-multiplicity profile after a star replacement at a circuit center

Let `g` be a finite independent family in `E × ℝ` over primitive lattice vectors `n k` with a
nonzero relation `∑ rₖ nₖ = 0`, and let `R` be the largest `|rₖ|`.
Let `v` lie over a positive multiple of the primitive vector `x` with `e x = ∑ nₖ`, the sum over
the `k` with `rₖ < 0`. If no positive coefficient is `R`, or if both `R` and `-R` occur and there
are at least two positive coefficients, then replacing `g t` by `v` decreases the profile, except
if `t` is the only index with `r_t = -R`, when it does not increase it
(Abramovich, Matsuki, Rashid, Proposition 5.9).
-/

public section

namespace HodgeAtoms

open TauCeti.Toric

variable {N E ι : Type*} [AddCommGroup N] [AddCommGroup E] [Module ℝ E] [Fintype ι]
  {i : N →+ E} {n : ι → N} {g : ι → E × ℝ} {β r : ι → ℝ}

/-- Adding a multiple of the relation makes the coefficient of a generator with `r t ≠ 0`
nonzero, and keeps the coefficients of the new relation. -/
theorem exists_coeff_ne_zero_of_relation (hr : ∑ k, r k • i (n k) = 0) {t : ι} (hrt : r t ≠ 0)
    {x : N} {a : ι → ℝ} (hxa : i x = ∑ k, a k • i (n k)) :
    ∃ a' : ι → ℝ, a' t ≠ 0 ∧ i x = ∑ k, a' k • i (n k) ∧
      ∀ j, a' j * r t - a' t * r j = a j * r t - a t * r j := by
  by_cases hat : a t = 0
  · refine ⟨fun k => a k + r k, by simpa [hat] using hrt, ?_, fun j => by ring⟩
    simp only [add_smul, Finset.sum_add_distrib]
    rw [hr, add_zero, hxa]
  · exact ⟨a, hat, hxa, fun _ => rfl⟩

/-- Star replacement at the center of the negative side of a circuit: the profile decreases,
except possibly when the replaced generator is the only one with coefficient `-R`. -/
@[blueprint "cone_pi_profile_circuit_center_update"]
theorem conePiProfile_center_update [DecidableEq ι] (hi : IsIntegralLattice i)
    (hg : LinearIndependent ℝ g) (hn : ∀ k, TauCeti.IsPrimitive (n k)) (hβ : ∀ k, 0 < β k)
    (hgn : ∀ k, i (n k) = β k • (g k).1) (hr : ∑ k, r k • i (n k) = 0) 
    {t : ι} (hrt0 : r t ≠ 0)
    {R : ℝ} (hR : ∀ k, |r k| ≤ R) (hRe : ∃ k, |r k| = R)
    (hside : (∀ k, r k ≠ R) ∨
      (∃ k, r k = -R) ∧ (∃ k, r k = R) ∧ ∀ t, ∃ k, k ≠ t ∧ 0 < r k)
    {v : E × ℝ} {x : N} {b e : ℝ} (hx : TauCeti.IsPrimitive x) (hb : 0 < b)
    (hxv : i x = b • v.1) (he : 1 ≤ e)
    (hxa : i x = ∑ k, (if r k < 0 then e⁻¹ else 0) • i (n k))
    (hgv : LinearIndependent ℝ (Function.update g t v))
    (hs : (PointedCone.hull ℝ (Set.range g)).IsSimplicial)
    (hs' : (PointedCone.hull ℝ (Set.range (Function.update g t v))).IsSimplicial) :
    (¬ (r t = -R ∧ ∀ s, r s = -R → s = t) →
        conePiProfile i (PointedCone.hull ℝ (Set.range (Function.update g t v))) hs' <
          conePiProfile i (PointedCone.hull ℝ (Set.range g)) hs) ∧
      ((r t = -R ∧ ∀ s, r s = -R → s = t) →
        conePiProfile i (PointedCone.hull ℝ (Set.range (Function.update g t v))) hs' ≤
          conePiProfile i (PointedCone.hull ℝ (Set.range g)) hs) := by
  have hr0 : r ≠ 0 := fun h => hrt0 (congrFun h t)
  have hρ0 : 0 < e⁻¹ := inv_pos.2 (lt_of_lt_of_le one_pos he)
  have hρ1 : e⁻¹ ≤ 1 := inv_le_one_of_one_le₀ he
  have hR0 : 0 < R := lt_of_lt_of_le (abs_pos.2 hrt0) (hR t)
  obtain ⟨C, hC, hCr⟩ := exists_piMultiplicity_omit_eq hi hg hn hβ hgn hr hr0
  obtain ⟨a', ha't, hxa', ha'eq⟩ := exists_coeff_ne_zero_of_relation hr hrt0 hxa
  have hup := piMultiplicity_omit_update_eq hi hg hn hβ hgn hr hr0 hCr hx hb hxv hxa' ha't hgv
  simp only [ha'eq] at hup
  -- the coefficients of the new relation
  obtain ⟨r', hr't, hr'ne⟩ : ∃ r' : ι → ℝ, r' t = -r t ∧ ∀ k, k ≠ t →
      r' k = (if r k < 0 then e⁻¹ else 0) * r t - (if r t < 0 then e⁻¹ else 0) * r k :=
    ⟨fun k => if k = t then -r t else
      (if r k < 0 then e⁻¹ else 0) * r t - (if r t < 0 then e⁻¹ else 0) * r k, by simp,
      fun k hk => by simp [hk]⟩
  obtain ⟨hn', hβ', hgn', hr', hr'0⟩ := relation_update hn hβ hgn hr hr0 hx hb hxv hxa' ha't
    hr't (fun k hk => (hr'ne k hk).trans (ha'eq k).symm)
  have hup' : ∀ j, (piMultiplicity i
      (PointedCone.hull ℝ (Function.update g t v '' {k | k ≠ j})) : ℝ) = C * |r' j| := by
    intro j
    rw [hup j]
    by_cases hj : j = t
    · rw [ite_eq_left hj, hj, hr't, abs_neg]
    · rw [ite_eq_right hj, hr'ne j hj]
  clear hup
  -- the profile data of both cones in terms of the coefficients
  obtain ⟨hle, p, -, hptop⟩ :=
    piMultiplicity_omit_le_piTopMultiplicity_and_exists_eq hi hg hn hβ hgn hr hr0
  obtain ⟨hle', p', -, hptop'⟩ :=
    piMultiplicity_omit_le_piTopMultiplicity_and_exists_eq hi hgv hn' hβ' hgn' hr' hr'0
  have hd : IsPiDependent (PointedCone.hull ℝ (Set.range g)) := by
    rw [← Set.image_univ]
    exact isPiDependent_omit_of_relation hg hβ hgn hr hr0 fun k _ => Set.mem_univ k
  have hd' : IsPiDependent (PointedCone.hull ℝ (Set.range (Function.update g t v))) := by
    rw [← Set.image_univ]
    exact isPiDependent_omit_of_relation hgv hβ' hgn' hr' hr'0 fun k _ => Set.mem_univ k
  have hcount := piTopCount_hull_range hi hg hn hβ hgn hr hr0
  have hcount' := piTopCount_hull_range hi hgv hn' hβ' hgn' hr' hr'0
  have hcirc := finrank_piCircuit_hull_range hg hβ hgn hr hr0 hs hd
  have hcirc' := finrank_piCircuit_hull_range hgv hβ' hgn' hr' hr'0 hs' hd'
  have htopR : (piTopMultiplicity i (PointedCone.hull ℝ (Set.range g)) : ℝ) = C * R := by
    refine le_antisymm ?_ ?_
    · rw [← hptop, hCr p]
      exact mul_le_mul_of_nonneg_left (hR p) hC.le
    · obtain ⟨k, hk⟩ := hRe
      rw [← hk, ← hCr k]
      exact Nat.cast_le.2 (hle k)
  have hset : {j | piMultiplicity i (PointedCone.hull ℝ (g '' {k | k ≠ j})) =
      piTopMultiplicity i (PointedCone.hull ℝ (Set.range g))} = {j | |r j| = R} := by
    ext j
    refine (Nat.cast_inj (R := ℝ)).symm.trans ?_
    rw [hCr j, htopR]
    exact mul_right_inj' hC.ne'
  -- bounds for the new coefficients
  have hbt : |r' t| ≤ R := by rw [hr't, abs_neg]; exact hR t
  have hpos : 0 < r t → ∀ j, j ≠ t → |r' j| = R → r t = R := by
    intro ht j hj h
    rw [hr'ne j hj, ite_eq_right ht.not_gt, zero_mul, sub_zero] at h
    refine le_antisymm ((le_abs_self _).trans (hR t)) ?_
    rw [← h]
    by_cases hj0 : r j < 0
    · rw [ite_eq_left hj0, abs_of_pos (mul_pos hρ0 ht)]
      exact mul_le_of_le_one_left ht.le hρ1
    · rw [ite_eq_right hj0, zero_mul, abs_zero]
      exact ht.le
  have hneg : r t < 0 → ∀ j, j ≠ t → r j < 0 → |r' j| < R := by
    intro ht j hj hj0
    rw [hr'ne j hj, ite_eq_left hj0, ite_eq_left ht, ← mul_sub, abs_mul, abs_of_pos hρ0]
    have h1 := (abs_le.1 (hR t)).1
    have h2 := (abs_le.1 (hR j)).1
    have h3 : |r t - r j| < R := abs_lt.2 ⟨by linarith, by linarith⟩
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hρ1) h3
  have hnegpos : r t < 0 → ∀ j, j ≠ t → 0 < r j → |r' j| ≤ r j := by
    intro ht j hj hj0
    rw [hr'ne j hj, ite_eq_right hj0.not_gt, ite_eq_left ht, zero_mul, zero_sub, abs_neg,
      abs_of_pos (mul_pos hρ0 hj0)]
    exact mul_le_of_le_one_left hj0.le hρ1
  have hzero : ∀ j, r j = 0 → r' j = 0 := by
    intro j hj
    rw [hr'ne j fun h => hrt0 (h ▸ hj), hj, ite_eq_right (lt_irrefl _), zero_mul, mul_zero,
      sub_zero]
  have hbound : ∀ j, |r' j| ≤ R := by
    intro j
    by_cases hj : j = t
    · rw [hj]; exact hbt
    by_cases hjz : r j = 0
    · rw [hzero j hjz, abs_zero]; exact hR0.le
    rcases lt_or_gt_of_ne hrt0 with ht | ht
    · rcases lt_or_gt_of_ne hjz with hj0 | hj0
      · exact (hneg ht j hj hj0).le
      · exact (hnegpos ht j hj hj0).trans ((le_abs_self _).trans (hR j))
    · rw [hr'ne j hj, ite_eq_right ht.not_gt, zero_mul, sub_zero]
      refine le_trans ?_ ((le_abs_self _).trans (hR t))
      by_cases hj0 : r j < 0
      · rw [ite_eq_left hj0, abs_of_pos (mul_pos hρ0 ht)]
        exact mul_le_of_le_one_left ht.le hρ1
      · rw [ite_eq_right hj0, zero_mul, abs_zero]
        exact ht.le
  -- a smaller largest multiplicity gives a smaller profile
  have htople : piTopMultiplicity i (PointedCone.hull ℝ (Set.range (Function.update g t v))) ≤
      piTopMultiplicity i (PointedCone.hull ℝ (Set.range g)) := by
    refine (Nat.cast_le (α := ℝ)).1 ?_
    rw [← hptop', hup' p', htopR]
    exact mul_le_mul_of_nonneg_left (hbound p') hC.le
  rcases htople.lt_or_eq with hlt | heq
  · have h := conePiProfile_lt_of_piTopMultiplicity_lt hs hs' hd hd' hlt
    exact ⟨fun _ => h, fun _ => h.le⟩
  have hset' : {j | piMultiplicity i
      (PointedCone.hull ℝ (Function.update g t v '' {k | k ≠ j})) =
      piTopMultiplicity i (PointedCone.hull ℝ (Set.range (Function.update g t v)))} =
      {j | |r' j| = R} := by
    ext j
    refine (Nat.cast_inj (R := ℝ)).symm.trans ?_
    rw [hup' j, heq, htopR]
    exact mul_right_inj' hC.ne'
  have hp'R : |r' p'| = R := (Set.ext_iff.1 hset' p').1 hptop'
  rw [hset] at hcount
  rw [hset'] at hcount'
  have hk0 : 0 < {k | r k ≠ 0}.ncard := (Set.ncard_pos (Set.toFinite _)).2 ⟨t, hrt0⟩
  have hkle : {k | r' k ≠ 0}.ncard ≤ {k | r k ≠ 0}.ncard :=
    Set.ncard_le_ncard (fun k hk h => hk (hzero k h)) (Set.toFinite _)
  have htwo : ∀ j l, j ≠ l → |r j| = R → |r l| = R → 2 ≤ {j | |r j| = R}.ncard := by
    intro j l hjl hj hl
    rw [← Set.ncard_pair hjl]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro k (rfl | rfl)
    · exact hj
    · exact hl
  have habsR : ∀ {j}, r j = R → |r j| = R := fun h => by rw [h, abs_of_pos hR0]
  have habsnR : ∀ {j}, r j = -R → |r j| = R := fun h => by rw [h, abs_neg, abs_of_pos hR0]
  -- strict decrease from the three later entries of the profile
  have hfin : 2 ≤ {j | |r j| = R}.ncard →
      ({j | |r' j| = R}.ncard ≤ 1 ∨ {k | r' k ≠ 0}.ncard < {k | r k ≠ 0}.ncard ∨
        {j | |r' j| = R}.ncard < {j | |r j| = R}.ncard) →
      conePiProfile i (PointedCone.hull ℝ (Set.range (Function.update g t v))) hs' <
        conePiProfile i (PointedCone.hull ℝ (Set.range g)) hs := by
    intro h2 h
    refine conePiProfile_lt_of_piTopMultiplicity_eq hs hs' hd hd' heq (hcount ▸ h2)
      (hcirc ▸ hk0) ?_
    rw [hcount, hcount', hcirc, hcirc']
    omega
  rcases lt_or_gt_of_ne hrt0 with ht | ht
  · -- the replaced generator is on the negative side
    rcases hside with hside | ⟨⟨s₀, hs₀⟩, ⟨p₀, hp₀⟩, -⟩
    · -- only the face omitting the new generator can have the largest multiplicity
      have honly : ∀ j, |r' j| = R → j = t := by
        intro j hj
        by_contra hjt
        have hjz : r j ≠ 0 := fun h => by
          rw [hzero j h, abs_zero] at hj
          exact hR0.ne hj
        rcases lt_or_gt_of_ne hjz with hj0 | hj0
        · exact (hneg ht j hjt hj0).ne hj
        · refine hside j (le_antisymm ((le_abs_self _).trans (hR j)) ?_)
          rw [← hj]
          exact hnegpos ht j hjt hj0
      have hcount1 : {j | |r' j| = R}.ncard ≤ 1 :=
        (Set.ncard_le_ncard (t := {t}) (fun j hj => honly j hj) (Set.finite_singleton t)).trans
          (Set.ncard_singleton t).le
      have hrt : r t = -R := by
        have h := hp'R
        rw [honly p' hp'R, hr't, abs_neg, abs_of_neg ht] at h
        linarith
      refine ⟨fun hex => ?_, fun _ =>
        conePiProfile_le_of_piTopCount_le_one hs hs' hd hd' heq (hcount' ▸ hcount1)⟩
      obtain ⟨s, hs1, hst⟩ : ∃ s, r s = -R ∧ s ≠ t := by
        by_contra hcon
        push Not at hcon
        exact hex ⟨hrt, hcon⟩
      exact hfin (htwo s t hst (habsnR hs1) (habsnR hrt)) (Or.inl hcount1)
    · have h2 : 2 ≤ {j | |r j| = R}.ncard :=
        htwo s₀ p₀ (fun h => by rw [h, hp₀] at hs₀; linarith) (habsnR hs₀) (habsR hp₀)
      have hsub : {j | |r' j| = R} ⊆ {j | |r j| = R} := by
        intro j hj
        by_cases hjt : j = t
        · have h : |r' j| = R := hj
          rw [hjt, hr't, abs_neg] at h
          rw [hjt]
          exact h
        have hjz : r j ≠ 0 := fun h => by
          have h1 : |r' j| = R := hj
          rw [hzero j h, abs_zero] at h1
          exact hR0.ne h1
        rcases lt_or_gt_of_ne hjz with hj0 | hj0
        · exact absurd hj (hneg ht j hjt hj0).ne
        · refine le_antisymm (hR j) ?_
          have h : |r' j| = R := hj
          rw [← h, abs_of_pos hj0]
          exact hnegpos ht j hjt hj0
      constructor
      · intro hex
        obtain ⟨s, hs1, hst⟩ : ∃ s, r s = -R ∧ s ≠ t := by
          by_contra hcon
          push Not at hcon
          exact hex ⟨hcon s₀ hs₀ ▸ hs₀, hcon⟩
        refine hfin h2 (Or.inr (Or.inr (Set.ncard_lt_ncard ⟨hsub, fun h => ?_⟩ (Set.toFinite _))))
        have hs2 : |r' s| = R := h (habsnR hs1)
        exact (hneg ht s hst (by rw [hs1]; linarith)).ne hs2
      · intro _
        rcases hkle.lt_or_eq with hk | hk
        · exact (hfin h2 (Or.inr (Or.inl hk))).le
        rcases (Set.ncard_le_ncard hsub (Set.toFinite _)).lt_or_eq with hc | hc
        · exact (hfin h2 (Or.inr (Or.inr hc))).le
        · exact (conePiProfile_eq_of_piTopMultiplicity_eq hs hs' hd hd' heq
            (hcirc'.trans (hk.trans hcirc.symm)) (hcount'.trans (hc.trans hcount.symm))).le
  · -- the replaced generator is on the positive side
    have hrt : r t = R := by
      by_cases hp't : p' = t
      · have h := hp'R
        rwa [hp't, hr't, abs_neg, abs_of_pos ht] at h
      · exact hpos ht p' hp't hp'R
    refine ⟨fun _ => ?_, fun h => absurd h.1 (by rw [hrt]; linarith)⟩
    rcases hside with hside | ⟨⟨s₀, hs₀⟩, -, htwoP⟩
    · exact absurd hrt (hside t)
    · refine hfin (htwo s₀ t (fun h => by rw [h, hrt] at hs₀; linarith) (habsnR hs₀) (habsR hrt))
        (Or.inr (Or.inl ?_))
      obtain ⟨k, hkt, hk⟩ := htwoP t
      refine Set.ncard_lt_ncard ⟨fun j hj h => hj (hzero j h), fun h => ?_⟩ (Set.toFinite _)
      refine h (a := k) hk.ne' ?_
      rw [hr'ne k hkt, ite_eq_right hk.not_gt, ite_eq_right ht.not_gt, zero_mul, zero_mul,
        sub_zero]

end HodgeAtoms
