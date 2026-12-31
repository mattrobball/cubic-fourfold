module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.coordinate_derivations.graded_completion_extension
public import Mathlib.Algebra.BigOperators.Ring.Finset

public section

open DirectSum

/-- Super Leibniz rule for the homogeneous coordinate operators `D_j`.

`S_w`, the signed convolution and the operators `D_j` are those of
`HodgeAtoms.signedCoefficientFamily` and of
`HodgeAtoms.coordinateShiftHomog` (the homogeneous `D_j` of
`graded_completion_extension`). The assembled map `D : S → S` is the same
`DirectSum.toModule` formula written inside
`HodgeAtoms.gradedCompletionExtension`; that file does not export a named `D_j`
on `S`. The identity is the coefficientwise equality in `S_{w+v-d(j)}`. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.coordinate_derivations.completed_super_leibniz"]
theorem HodgeAtoms.completedSuperLeibniz
    {𝕜 R : Type*} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R]
    (𝒜 : ℤ → Submodule 𝕜 R) [GradedAlgebra 𝒜]
    {J : Type*} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2)
    (oddPieceZero : ∀ n : ℤ, Odd n → 𝒜 n = ⊥)
    (degreeParity : ∀ j : J, (d j : ZMod 2) = ε j)
    (j : J) :
    let fam := HodgeAtoms.signedCoefficientFamily 𝒜 d ε oddPieceZero degreeParity
    let Index := ↥fam.2.2.1
    let piece := fam.2.2.2.1
    let S := fam.2.2.2.2.1
    let _ : ∀ w, AddCommMonoid (piece w) := fun w => by
      unfold piece fam HodgeAtoms.signedCoefficientFamily
      infer_instance
    let _ : ∀ w, Module 𝕜 (piece w) := fun w => by
      unfold piece fam HodgeAtoms.signedCoefficientFamily
      infer_instance
    let _ : AddCommMonoid S := by
      change AddCommMonoid (DirectSum ℤ piece)
      infer_instance
    let _ : Module 𝕜 S := by
      change Module 𝕜 (DirectSum ℤ piece)
      infer_instance
    let conv : ∀ w v : ℤ, piece w → piece v → piece (w + v) := fam.2.2.2.2.2
    let ofPiece (iw : ℤ) (x : piece iw) : S := by
      change DirectSum ℤ piece
      exact DirectSum.lof 𝕜 ℤ piece iw x
    let component (s : S) (iw : ℤ) : piece iw :=
      (show DirectSum ℤ piece from s) iw
    let D : S →ₗ[𝕜] S :=
      DirectSum.toModule 𝕜 ℤ S fun iw =>
        (DirectSum.lof 𝕜 ℤ piece (iw - d j)).comp
          (HodgeAtoms.coordinateShiftHomog 𝒜 d ε j iw)
    (∀ (iw : ℤ) (x : piece iw),
      D (ofPiece iw x) =
        ofPiece (iw - d j)
          (HodgeAtoms.coordinateShiftHomog 𝒜 d ε j iw x)) ∧
    ∀ (w v : ℤ) (a : piece w) (b : piece v) (K : Index),
      (component (D (ofPiece (w + v) (conv w v a b))) (w + v - d j) K : R) =
        (conv (w - d j) v (HodgeAtoms.coordinateShiftHomog 𝒜 d ε j w a) b K : R) +
          algebraMap 𝕜 R ((-1 : 𝕜) ^ ((ε j).val * (w : ZMod 2).val)) *
            (conv w (v - d j) a (HodgeAtoms.coordinateShiftHomog 𝒜 d ε j v b) K : R) := by
  intro fam Index piece S _ _ _ _ conv ofPiece component D
  have hDplace (iw : ℤ) (x : piece iw) :
      D (ofPiece iw x) =
        ofPiece (iw - d j) (HodgeAtoms.coordinateShiftHomog 𝒜 d ε j iw x) := by
    with_unfolding_all
      exact DirectSum.toModule_lof (M := piece) 𝕜 iw x
  refine ⟨hDplace, ?_⟩
  intro w v a b K
  let koszul (A B : J →₀ ℕ) : ℕ :=
    ∑ i : J, ∑ t : J,
      if t < i then (ε i).val * (ε t).val * A i * B t else 0
  let tauExp (I : J →₀ ℕ) : ℕ :=
    (ε j).val * ∑ k : J, if k < j then (ε k).val * I k else 0
  let extraRight (A : J →₀ ℕ) : ℕ :=
    ∑ i : J, if j < i then (ε i).val * (ε j).val * A i else 0
  let signR (n : ℕ) : R := algebraMap 𝕜 R ((-1 : 𝕜) ^ n)
  have hsignR_mul (n m : ℕ) : signR (n + m) = signR n * signR m := by
    simp [signR, pow_add]
  have hsignR_mod (n m : ℕ) (h : (n : ZMod 2) = (m : ZMod 2)) :
      signR n = signR m := by
    dsimp [signR]
    congr 1
    refine neg_one_pow_congr ?_
    rw [Nat.even_iff, Nat.even_iff]
    have hnm : n % 2 = m % 2 := (ZMod.natCast_eq_natCast_iff' n m 2).mp h
    rw [hnm]
  have hsignR_two (n k : ℕ) : signR (n + 2 * k) = signR n := by
    apply hsignR_mod
    rw [Nat.cast_add, Nat.cast_mul]
    have : (2 : ZMod 2) = 0 := rfl
    simp [this]
  have hG := HodgeAtoms.gradedCompletionExtension 𝒜 d ε oddPieceZero degreeParity j
  have hhomog := hG.2.2.2.2.2.2.1
  have hformula := hG.2.2.2.2.2.2.2.2.2.1
  have hDj (iw : ℤ) (x : piece iw) (I : Index) :
      (HodgeAtoms.coordinateShiftHomog 𝒜 d ε j iw x I : R) =
        if h : ∀ t : J, ε t = 1 →
            (I.val + Finsupp.single j (1 : ℕ)) t ≤ 1 then
          signR (tauExp I.val) * ((I.val j + 1 : ℕ) : R) *
            (x ⟨I.val + Finsupp.single j (1 : ℕ), h⟩ : R)
        else 0 := by
    have hf := hformula iw x I
    rw [hhomog iw x, DirectSum.lof_apply] at hf
    simpa [signR, tauExp, map_pow, map_neg] using hf
  have hDj_pos (iw : ℤ) (x : piece iw) (I : Index)
      (hplus : ∀ t : J, ε t = 1 →
        (I.val + Finsupp.single j (1 : ℕ)) t ≤ 1) :
      (HodgeAtoms.coordinateShiftHomog 𝒜 d ε j iw x I : R) =
        signR (tauExp I.val) * ((I.val j + 1 : ℕ) : R) *
          (x ⟨I.val + Finsupp.single j (1 : ℕ), hplus⟩ : R) := by
    have h := hDj iw x I
    rw [dite_eq_left hplus] at h
    exact h
  have hDj_neg (iw : ℤ) (x : piece iw) (I : Index)
      (hnot : ¬ ∀ t : J, ε t = 1 →
        (I.val + Finsupp.single j (1 : ℕ)) t ≤ 1) :
      (HodgeAtoms.coordinateShiftHomog 𝒜 d ε j iw x I : R) = 0 := by
    have h := hDj iw x I
    rw [dite_eq_right hnot] at h
    exact h
  have hidxR {iw : ℤ} (x : piece iw) {I I' : Index} (h : I.val = I'.val) :
      (x I : R) = (x I' : R) := by
    have : I = I' := Subtype.ext h
    subst this
    rfl
  have hadm_of_le {I : J →₀ ℕ} {L : Index} (hIL : I ≤ L.val) :
      ∀ t : J, ε t = 1 → I t ≤ 1 :=
    fun t ht => (hIL t).trans (L.property t ht)
  have hconv (iw iv : ℤ) (x : piece iw) (y : piece iv) (L : Index) :
      (conv iw iv x y L : R) =
        ∑ I ∈ (Finset.Iic L.1).attach,
          signR (koszul I.1 (L.1 - I.1)) *
            (x ⟨I.1, fun t ht => (Finset.mem_Iic.mp I.2 t).trans (L.2 t ht)⟩ : R) *
            (y ⟨L.1 - I.1, fun t ht => by
              rw [Finsupp.tsub_apply]
              exact (Nat.sub_le _ _).trans (L.2 t ht)⟩ : R) := by
    have hsmul :
        (conv iw iv x y L : R) =
          ∑ I ∈ (Finset.Iic L.1).attach,
            ((-1 : 𝕜) ^ ∑ i : J, ∑ t : J,
                if t < i then (ε i).val * (ε t).val * I.1 i * (L.1 - I.1) t else 0) •
              ((x ⟨I.1, fun t ht => (Finset.mem_Iic.mp I.2 t).trans (L.2 t ht)⟩ : R) *
                (y ⟨L.1 - I.1, fun t ht => by
                  rw [Finsupp.tsub_apply]
                  exact (Nat.sub_le _ _).trans (L.2 t ht)⟩ : R)) := by
      simp only [conv, fam]
      conv_lhs => unfold HodgeAtoms.signedCoefficientFamily; dsimp only
      rw [Submodule.coe_sum (p := 𝒜 (iw + iv - Finsupp.weight d L.1))]
    rw [hsmul]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Algebra.smul_def, mul_assoc]
  have hzero_of_odd {iw : ℤ} (x : piece iw) (I : Index)
      (h : Odd (iw - Finsupp.weight d I.1)) : (x I : R) = 0 := by
    have hbot : 𝒜 (iw - Finsupp.weight d I.1) = ⊥ := oddPieceZero _ h
    have hmem : (x I : R) ∈ 𝒜 (iw - Finsupp.weight d I.1) := (x I).property
    have hmem' : (x I : R) ∈ (⊥ : Submodule 𝕜 R) := hbot ▸ hmem
    simpa [Submodule.mem_bot] using hmem'
  have heven_cast {n m : ℤ} (h : Even (n - m)) : (n : ZMod 2) = (m : ZMod 2) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    have h' : (2 : ℤ) ∣ n - m := even_iff_two_dvd.mp h
    simpa [neg_sub] using (dvd_neg.mpr h')
  have hzmod_val (z : ZMod 2) : (z.val : ZMod 2) = z := ZMod.natCast_zmod_val z
  have hval_eq_one {z : ZMod 2} (h : z.val = 1) : z = 1 := by
    have hz := hzmod_val z
    simp [h] at hz
    exact hz.symm
  have hval_eq_zero {z : ZMod 2} (h : z.val = 0) : z = 0 := by
    have hz := hzmod_val z
    simp [h] at hz
    exact hz.symm
  have hval01 (z : ZMod 2) : z.val = 0 ∨ z.val = 1 := by
    have : z.val ≤ 1 := Nat.lt_succ_iff.mp (ZMod.val_lt z)
    exact Nat.le_one_iff_eq_zero_or_eq_one.mp this
  have hkoszul_add_left (A B : J →₀ ℕ) :
      koszul (A + Finsupp.single j (1 : ℕ)) B =
        koszul A B +
          ∑ t : J, (if t < j then (ε j).val * (ε t).val * B t else 0) := by
    dsimp [koszul]
    have hterm (i t : J) :
        (if t < i then
            (ε i).val * (ε t).val * (A i + (Finsupp.single j (1 : ℕ)) i) * B t
          else 0) =
          (if t < i then (ε i).val * (ε t).val * A i * B t else 0) +
            (if t < i then
                (ε i).val * (ε t).val * (if j = i then 1 else 0) * B t
              else 0) := by
      rw [Finsupp.single_apply]
      by_cases hti : t < i
      · simp only [hti, ↓reduceIte]; ring
      · simp only [hti, ↓reduceIte]
    have hsum :
        (∑ i : J, ∑ t : J,
            if t < i then
              (ε i).val * (ε t).val * (A i + (Finsupp.single j (1 : ℕ)) i) * B t
            else 0) =
          (∑ i : J, ∑ t : J, if t < i then (ε i).val * (ε t).val * A i * B t else 0) +
            ∑ i : J, ∑ t : J,
              if t < i then
                (ε i).val * (ε t).val * (if j = i then 1 else 0) * B t
              else 0 := by
      refine Eq.trans (Fintype.sum_congr _ _ fun i =>
          Eq.trans (Fintype.sum_congr _ _ fun t => hterm i t)
            Finset.sum_add_distrib) Finset.sum_add_distrib
    refine hsum.trans ?_
    congr 1
    have hextra :
        (∑ i : J, ∑ t : J,
            if t < i then
              (ε i).val * (ε t).val * (if j = i then 1 else 0) * B t
            else 0) =
          ∑ t : J, (if t < j then (ε j).val * (ε t).val * B t else 0) := by
      refine (Fintype.sum_eq_single (j : J) ?_).trans ?_
      · intro i hi
        refine Fintype.sum_eq_zero _ fun t => ?_
        have hji : ¬ j = i := hi.symm
        by_cases hti : t < i <;> simp [hti, hji]
      · refine Fintype.sum_congr _ _ fun t => ?_
        simp
    exact hextra
  have htau_of_left (B : J →₀ ℕ) :
      ∑ t : J, (if t < j then (ε j).val * (ε t).val * B t else 0) = tauExp B := by
    dsimp [tauExp]
    have hfactor (t : J) :
        (if t < j then (ε j).val * (ε t).val * B t else 0) =
          (ε j).val * (if t < j then (ε t).val * B t else 0) := by
      split_ifs <;> simp [Nat.mul_assoc]
    simp_rw [hfactor, ← Finset.mul_sum]
  have hkoszul_add_right (A B : J →₀ ℕ) :
      koszul A (B + Finsupp.single j (1 : ℕ)) =
        koszul A B + extraRight A := by
    dsimp [koszul, extraRight]
    have hterm (i t : J) :
        (if t < i then
            (ε i).val * (ε t).val * A i * (B t + (Finsupp.single j (1 : ℕ)) t)
          else 0) =
          (if t < i then (ε i).val * (ε t).val * A i * B t else 0) +
            (if t < i then
                (ε i).val * (ε t).val * A i * (if j = t then 1 else 0)
              else 0) := by
      rw [Finsupp.single_apply]
      by_cases hti : t < i
      · simp only [hti, ↓reduceIte]; ring
      · simp only [hti, ↓reduceIte]
    have hsum :
        (∑ i : J, ∑ t : J,
            if t < i then
              (ε i).val * (ε t).val * A i * (B t + (Finsupp.single j (1 : ℕ)) t)
            else 0) =
          (∑ i : J, ∑ t : J, if t < i then (ε i).val * (ε t).val * A i * B t else 0) +
            ∑ i : J, ∑ t : J,
              if t < i then
                (ε i).val * (ε t).val * A i * (if j = t then 1 else 0)
              else 0 := by
      refine Eq.trans (Fintype.sum_congr _ _ fun i =>
          Eq.trans (Fintype.sum_congr _ _ fun t => hterm i t)
            Finset.sum_add_distrib) Finset.sum_add_distrib
    refine hsum.trans ?_
    congr 1
    refine Fintype.sum_congr _ _ fun i => ?_
    have hinner :
        (∑ t : J,
            if t < i then
              (ε i).val * (ε t).val * A i * (if j = t then 1 else 0)
            else 0) =
          if j < i then (ε i).val * (ε j).val * A i else 0 := by
      refine (Fintype.sum_eq_single (j : J) ?_).trans ?_
      · intro t ht
        have hjt : ¬ j = t := Ne.symm ht
        by_cases hti : t < i <;> simp [hti, hjt]
      · by_cases hji : j < i <;> simp [hji, mul_one]
    exact hinner
  have htauExp_add (A B : J →₀ ℕ) : tauExp (A + B) = tauExp A + tauExp B := by
    dsimp [tauExp]
    have hsplit (k : J) :
        (if k < j then (ε k).val * (A + B) k else 0) =
          (if k < j then (ε k).val * A k else 0) +
            (if k < j then (ε k).val * B k else 0) := by
      by_cases hk : k < j
      · simp only [hk, ↓reduceIte, Finsupp.add_apply, Nat.mul_add]
      · simp only [hk, ↓reduceIte]
    trans (ε j).val *
        ((∑ k : J, if k < j then (ε k).val * A k else 0) +
          ∑ k : J, if k < j then (ε k).val * B k else 0)
    · congr 1
      exact Eq.trans (Fintype.sum_congr _ _ fun k => hsplit k) Finset.sum_add_distrib
    · rw [Nat.mul_add]
  have htauExp_of_le {A L : J →₀ ℕ} (hA : A ≤ L) :
      tauExp L = tauExp A + tauExp (L - A) := by
    rw [← htauExp_add, add_tsub_cancel_of_le hA]
  have hcross (A : J →₀ ℕ) :
      tauExp A + extraRight A =
        (ε j).val *
          ∑ t : J, (if t ≠ j then (ε t).val * A t else 0) := by
    have hR :
        extraRight A =
          (ε j).val * ∑ i : J, (if j < i then (ε i).val * A i else 0) := by
      dsimp [extraRight]
      have hfactor (i : J) :
          (if j < i then (ε i).val * (ε j).val * A i else 0) =
            (ε j).val * (if j < i then (ε i).val * A i else 0) := by
        split_ifs <;> ring
      simp_rw [hfactor, ← Finset.mul_sum]
    rw [hR]
    dsimp [tauExp]
    rw [← Nat.mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Fintype.sum_congr _ _ fun t => ?_
    by_cases htj : t = j
    · simp [htj]
    · rcases lt_trichotomy t j with hlt | heq | hgt
      · simp [htj, hlt, not_lt.mpr (le_of_lt hlt)]
      · exact (htj heq).elim
      · simp [htj, hgt, not_lt.mpr (le_of_lt hgt)]
  have hweight_mod (I : J →₀ ℕ) :
      (Finsupp.weight d I : ZMod 2) = ∑ t : J, (I t : ZMod 2) * ε t := by
    rw [Finsupp.weight_eq_sum]
    simp [Int.cast_sum, Int.cast_mul, Int.cast_natCast, degreeParity, mul_comm]
  have hsumε_mod (I : J →₀ ℕ) :
      ((∑ t : J, (ε t).val * I t : ℕ) : ZMod 2) =
        ∑ t : J, (I t : ZMod 2) * ε t := by
    rw [Nat.cast_sum]
    refine Fintype.sum_congr _ _ fun t => ?_
    simp [Nat.cast_mul, ZMod.natCast_val, mul_comm]
  rw [hDplace]
  let shifted := HodgeAtoms.coordinateShiftHomog 𝒜 d ε j (w + v) (conv w v a b)
  have hcoeff : component (ofPiece (w + v - d j) shifted) (w + v - d j) = shifted := by
    with_unfolding_all
      exact DirectSum.lof_apply (M := piece) 𝕜 (w + v - d j) shifted
  refine (congrArg (fun x : piece (w + v - d j) => (x K : R)) hcoeff).trans ?_
  have hconv' (iw iv : ℤ) (x : piece iw) (y : piece iv) (L : Index) :
      (conv iw iv x y L : R) =
        ∑ I ∈ Finset.Iic L.1,
          if hI : I ∈ Finset.Iic L.1 then
            signR (koszul I (L.1 - I)) *
              (x ⟨I, hadm_of_le (Finset.mem_Iic.mp hI)⟩ : R) *
              (y ⟨L.1 - I, fun t ht => by
                rw [Finsupp.tsub_apply]
                exact (Nat.sub_le _ _).trans (L.2 t ht)⟩ : R)
          else 0 := by
    rw [hconv]
    trans ∑ I ∈ (Finset.Iic L.1).attach,
        if hI : I.1 ∈ Finset.Iic L.1 then
          signR (koszul I.1 (L.1 - I.1)) *
            (x ⟨I.1, hadm_of_le (Finset.mem_Iic.mp hI)⟩ : R) *
            (y ⟨L.1 - I.1, fun t ht => by
              rw [Finsupp.tsub_apply]
              exact (Nat.sub_le _ _).trans (L.2 t ht)⟩ : R)
        else 0
    · refine Finset.sum_congr rfl fun I _ => ?_
      simp [I.2]
    · exact Finset.sum_attach (s := Finset.Iic L.1)
        (fun I =>
          if hI : I ∈ Finset.Iic L.1 then
            signR (koszul I (L.1 - I)) *
              (x ⟨I, hadm_of_le (Finset.mem_Iic.mp hI)⟩ : R) *
              (y ⟨L.1 - I, fun t ht => by
                rw [Finsupp.tsub_apply]
                exact (Nat.sub_le _ _).trans (L.2 t ht)⟩ : R)
          else 0)
  change
      (HodgeAtoms.coordinateShiftHomog 𝒜 d ε j (w + v) (conv w v a b) K : R) =
        (conv (w - d j) v (HodgeAtoms.coordinateShiftHomog 𝒜 d ε j w a) b K : R) +
          signR ((ε j).val * (w : ZMod 2).val) *
            (conv w (v - d j) a (HodgeAtoms.coordinateShiftHomog 𝒜 d ε j v b) K : R)
  set M0 : J →₀ ℕ := K.val + Finsupp.single j (1 : ℕ) with hM0
  have hMj : M0 j = K.val j + 1 := by
    simp [M0, Finsupp.add_apply, Finsupp.single_eq_same]
  have hK_le_M : K.val ≤ M0 := le_self_add
  by_cases hadm : ∀ t : J, ε t = 1 → M0 t ≤ 1
  · -- admissible: M0 is an index
    have hLHS :
        (HodgeAtoms.coordinateShiftHomog 𝒜 d ε j (w + v) (conv w v a b) K : R) =
          signR (tauExp K.val) * ((K.val j + 1 : ℕ) : R) *
            (conv w v a b ⟨M0, hadm⟩ : R) :=
      hDj_pos (w + v) (conv w v a b) K hadm
    have hadmM {I : J →₀ ℕ} (hI : I ≤ M0) :
        ∀ t : J, ε t = 1 → I t ≤ 1 :=
      fun t ht => (hI t).trans (hadm t ht)
    have hKj0 (hε : ε j = 1) : K.val j = 0 := by
      have : M0 j ≤ 1 := hadm j hε
      have := hMj
      omega
    let g : (J →₀ ℕ) → R := fun A =>
      if hA : ∀ t : J, ε t = 1 → A t ≤ 1 then
        signR (koszul A (M0 - A)) * (a ⟨A, hA⟩ : R) *
          (b ⟨M0 - A, fun t ht => by
            rw [Finsupp.tsub_apply]
            exact (Nat.sub_le _ _).trans (hadm t ht)⟩ : R)
      else 0
    have hg_of_le {A : J →₀ ℕ} (hA : A ≤ M0) :
        g A =
          signR (koszul A (M0 - A)) * (a ⟨A, hadmM hA⟩ : R) *
            (b ⟨M0 - A, fun t ht => by
              rw [Finsupp.tsub_apply]
              exact (Nat.sub_le _ _).trans (hadm t ht)⟩ : R) := by
      show (if h : ∀ t : J, ε t = 1 → A t ≤ 1 then
          signR (koszul A (M0 - A)) * (a ⟨A, h⟩ : R) *
            (b ⟨M0 - A, fun t ht => by
              rw [Finsupp.tsub_apply]
              exact (Nat.sub_le _ _).trans (hadm t ht)⟩ : R)
        else 0) =
        signR (koszul A (M0 - A)) * (a ⟨A, hadmM hA⟩ : R) *
          (b ⟨M0 - A, fun t ht => by
            rw [Finsupp.tsub_apply]
            exact (Nat.sub_le _ _).trans (hadm t ht)⟩ : R)
      exact dite_eq_left (hadmM hA)
    have hconvM :
        (conv w v a b ⟨M0, hadm⟩ : R) = ∑ A ∈ Finset.Iic M0, g A := by
      erw [hconv' w v a b ⟨M0, hadm⟩]
      refine Finset.sum_congr rfl fun A hA => ?_
      have hle : A ≤ M0 := Finset.mem_Iic.mp hA
      simp only [hA, ↓reduceDIte]
      rw [hg_of_le hle]
    have hplus_le {I : J →₀ ℕ} (hI : I ≤ K.val) :
        I + Finsupp.single j (1 : ℕ) ≤ M0 := by
      intro t
      simp only [M0, Finsupp.add_apply]
      exact add_le_add (hI t) le_rfl
    have hplus_adm {I : J →₀ ℕ} (hI : I ≤ K.val) :
        ∀ t : J, ε t = 1 → (I + Finsupp.single j (1 : ℕ)) t ≤ 1 :=
      hadmM (hplus_le hI)
    have hsub_plus {I : J →₀ ℕ} (hI : I ≤ K.val) :
        M0 - (I + Finsupp.single j (1 : ℕ)) = K.val - I := by
      ext t
      simp only [M0, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
      have hIt : I t ≤ K.val t := hI t
      by_cases ht : j = t
      · subst t
        simp only [↓reduceIte]
        omega
      · simp only [ht, ↓reduceIte, add_zero]
    have hsub_id {I : J →₀ ℕ} (hI : I ≤ K.val) :
        M0 - I = (K.val - I) + Finsupp.single j (1 : ℕ) := by
      ext t
      simp only [M0, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
      have hIt : I t ≤ K.val t := hI t
      by_cases ht : j = t
      · subst t
        simp only [↓reduceIte]
        omega
      · simp only [ht, ↓reduceIte, add_zero]
    have hfilter_left :
        (Finset.Iic M0).filter (fun A : J →₀ ℕ => A j ≠ 0) =
          (Finset.Iic K.val).image (fun I => I + Finsupp.single j (1 : ℕ)) := by
      ext A
      constructor
      · intro h
        have hAM : A ∈ Finset.Iic M0 := (Finset.mem_filter.mp h).1
        have hne : A j ≠ 0 := (Finset.mem_filter.mp h).2
        refine Finset.mem_image.mpr ⟨A - Finsupp.single j (1 : ℕ), ?_, ?_⟩
        · rw [Finset.mem_Iic]
          intro t
          have hAt : A t ≤ M0 t := (Finset.mem_Iic.mp hAM) t
          rw [Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases ht : j = t
          · subst t
            simp only [↓reduceIte]
            have hleA : 1 ≤ A j := Nat.one_le_iff_ne_zero.mpr hne
            have hAM' : A j ≤ K.val j + 1 := by
              simpa [M0, Finsupp.add_apply, Finsupp.single_eq_same] using hAt
            omega
          · simp only [ht, ↓reduceIte, tsub_zero]
            have hMt : M0 t = K.val t := by
              simp [M0, Finsupp.add_apply, ht]
            simpa [hMt] using hAt
        · have hle : Finsupp.single j (1 : ℕ) ≤ A := by
            intro t
            rw [Finsupp.single_apply]
            split_ifs with ht
            · subst t
              exact Nat.one_le_iff_ne_zero.mpr hne
            · exact Nat.zero_le _
          exact tsub_add_cancel_of_le hle
      · intro h
        rcases Finset.mem_image.mp h with ⟨I, hIK, rfl⟩
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · exact Finset.mem_Iic.mpr (hplus_le (Finset.mem_Iic.mp hIK))
        · simp [Finsupp.add_apply, Finsupp.single_eq_same]
    have hfilter_right :
        (Finset.Iic M0).filter (fun A : J →₀ ℕ => (M0 - A) j ≠ 0) =
          Finset.Iic K.val := by
      ext A
      constructor
      · intro h
        have hAM : A ∈ Finset.Iic M0 := (Finset.mem_filter.mp h).1
        have hne : (M0 - A) j ≠ 0 := (Finset.mem_filter.mp h).2
        rw [Finset.mem_Iic]
        intro t
        have hAt : A t ≤ M0 t := (Finset.mem_Iic.mp hAM) t
        by_cases ht : t = j
        · subst t
          have hne' : M0 j - A j ≠ 0 := by
            simpa [Finsupp.tsub_apply] using hne
          have hlt : A j < M0 j := Nat.sub_ne_zero_iff_lt.mp hne'
          have : A j < K.val j + 1 := by simpa [hMj] using hlt
          omega
        · have hMt : M0 t = K.val t := by
            simp [M0, Finsupp.add_apply, Ne.symm ht]
          simpa [hMt] using hAt
      · intro hAK
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hAK).trans hK_le_M), ?_⟩
        have hAj : A j ≤ K.val j := (Finset.mem_Iic.mp hAK) j
        have : K.val j + 1 - A j ≠ 0 := by omega
        simpa [Finsupp.tsub_apply, hMj] using this
    have hleft_reindex :
        ∑ A ∈ Finset.Iic M0, signR (tauExp K.val) * (A j : R) * g A =
          ∑ I ∈ Finset.Iic K.val,
            signR (tauExp K.val) * ((I j + 1 : ℕ) : R) *
              g (I + Finsupp.single j (1 : ℕ)) := by
      have hz :
          ∑ A ∈ Finset.Iic M0, signR (tauExp K.val) * (A j : R) * g A =
            ∑ A ∈ (Finset.Iic M0).filter (fun A : J →₀ ℕ => A j ≠ 0),
              signR (tauExp K.val) * (A j : R) * g A := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun A _ => ?_
        split_ifs with hne
        · rfl
        · have : A j = 0 := by
            simp at hne
            exact hne
          simp [this]
      have himg :
          ∑ A ∈ (Finset.Iic K.val).image (fun I => I + Finsupp.single j (1 : ℕ)),
              signR (tauExp K.val) * (A j : R) * g A =
            ∑ I ∈ Finset.Iic K.val,
              signR (tauExp K.val) *
                ((I + Finsupp.single j (1 : ℕ)) j : R) *
                g (I + Finsupp.single j (1 : ℕ)) := by
        rw [Finset.sum_image]
        intro x _ y _ hxy
        simpa [add_tsub_cancel_right] using congrArg
          (fun z : J →₀ ℕ => z - Finsupp.single j (1 : ℕ)) hxy
      rw [hz, hfilter_left, himg]
      refine Finset.sum_congr rfl fun I _ => ?_
      simp [Finsupp.add_apply, Finsupp.single_eq_same]
    have hright_reindex :
        ∑ A ∈ Finset.Iic M0, signR (tauExp K.val) * ((M0 - A) j : R) * g A =
          ∑ I ∈ Finset.Iic K.val,
            signR (tauExp K.val) * (((K.val - I) j + 1 : ℕ) : R) * g I := by
      have hz :
          ∑ A ∈ Finset.Iic M0, signR (tauExp K.val) * ((M0 - A) j : R) * g A =
            ∑ A ∈ (Finset.Iic M0).filter (fun A : J →₀ ℕ => (M0 - A) j ≠ 0),
              signR (tauExp K.val) * ((M0 - A) j : R) * g A := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun A _ => ?_
        split_ifs with hne
        · rfl
        · have : (M0 - A) j = 0 := by
            simp at hne
            exact hne
          simp [this]
      rw [hz, hfilter_right]
      refine Finset.sum_congr rfl fun I hI => ?_
      have hle : I ≤ K.val := Finset.mem_Iic.mp hI
      have hj : (M0 - I) j = (K.val - I) j + 1 := by
        have := congrArg (fun f : J →₀ ℕ => f j) (hsub_id hle)
        simpa [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.tsub_apply] using this
      simp [hj]
    have hLHS_sum :
        (HodgeAtoms.coordinateShiftHomog 𝒜 d ε j (w + v) (conv w v a b) K : R) =
          (∑ I ∈ Finset.Iic K.val,
              signR (tauExp K.val) * ((I j + 1 : ℕ) : R) *
                g (I + Finsupp.single j (1 : ℕ))) +
            ∑ I ∈ Finset.Iic K.val,
              signR (tauExp K.val) * (((K.val - I) j + 1 : ℕ) : R) * g I := by
      rw [hLHS, hconvM, Finset.mul_sum]
      have hpt :
          ∑ A ∈ Finset.Iic M0,
              signR (tauExp K.val) * ((K.val j + 1 : ℕ) : R) * g A =
            ∑ A ∈ Finset.Iic M0, signR (tauExp K.val) * (A j : R) * g A +
              ∑ A ∈ Finset.Iic M0, signR (tauExp K.val) * ((M0 - A) j : R) * g A := by
        refine (Finset.sum_congr rfl fun A hA => ?_).trans Finset.sum_add_distrib
        have hle : A ≤ M0 := Finset.mem_Iic.mp hA
        have hnat : A j + (M0 - A) j = K.val j + 1 := by
          have : A j + (M0 - A) j = M0 j := add_tsub_cancel_of_le (hle j)
          simpa [hMj] using this
        have hcast : ((K.val j + 1 : ℕ) : R) = (A j : R) + ((M0 - A) j : R) := by
          rw [← Nat.cast_add, hnat]
        rw [hcast, mul_add]
        ring
      rw [hpt, hleft_reindex, hright_reindex]
    have hRHS1 :
        (conv (w - d j) v (HodgeAtoms.coordinateShiftHomog 𝒜 d ε j w a) b K : R) =
          ∑ I ∈ Finset.Iic K.val,
            if hI : I ∈ Finset.Iic K.val then
              signR (koszul I (K.val - I)) * signR (tauExp I) *
                ((I j + 1 : ℕ) : R) *
                (a ⟨I + Finsupp.single j (1 : ℕ),
                  hplus_adm (Finset.mem_Iic.mp hI)⟩ : R) *
                (b ⟨K.val - I, fun t ht => by
                  rw [Finsupp.tsub_apply]
                  exact (Nat.sub_le _ _).trans (K.2 t ht)⟩ : R)
            else 0 := by
      erw [hconv']
      refine Finset.sum_congr rfl fun I hI => ?_
      simp only [hI, ↓reduceDIte]
      have hle : I ≤ K.val := Finset.mem_Iic.mp hI
      erw [hDj_pos w a ⟨I, hadm_of_le hle⟩ (hplus_adm hle)]
      ac_rfl
    have hL_adm {I : J →₀ ℕ} (hI : I ≤ K.val) :
        ∀ t : J, ε t = 1 → ((K.val - I) + Finsupp.single j (1 : ℕ)) t ≤ 1 := by
      intro t ht
      have h1 : ((K.val - I) + Finsupp.single j (1 : ℕ)) t = (M0 - I) t := by
        rw [hsub_id hI]
      rw [h1, Finsupp.tsub_apply]
      exact (Nat.sub_le _ _).trans (hadm t ht)
    have hRHS2 :
        (conv w (v - d j) a (HodgeAtoms.coordinateShiftHomog 𝒜 d ε j v b) K : R) =
          ∑ I ∈ Finset.Iic K.val,
            if hI : I ∈ Finset.Iic K.val then
              signR (koszul I (K.val - I)) * signR (tauExp (K.val - I)) *
                (((K.val - I) j + 1 : ℕ) : R) *
                (a ⟨I, hadm_of_le (Finset.mem_Iic.mp hI)⟩ : R) *
                (b ⟨(K.val - I) + Finsupp.single j (1 : ℕ),
                  hL_adm (Finset.mem_Iic.mp hI)⟩ : R)
            else 0 := by
      erw [hconv']
      refine Finset.sum_congr rfl fun I hI => ?_
      simp only [hI, ↓reduceDIte]
      have hle : I ≤ K.val := Finset.mem_Iic.mp hI
      erw [hDj_pos v b ⟨K.val - I, fun t ht => by
            rw [Finsupp.tsub_apply]
            exact (Nat.sub_le _ _).trans (K.2 t ht)⟩ (hL_adm hle)]
      ac_rfl
    have hsign_left {I : J →₀ ℕ} (hI : I ≤ K.val) :
        signR (tauExp K.val) * signR (koszul (I + Finsupp.single j (1 : ℕ)) (K.val - I)) =
          signR (tauExp I) * signR (koszul I (K.val - I)) := by
      have hτ : tauExp K.val = tauExp I + tauExp (K.val - I) := htauExp_of_le hI
      have hk : koszul (I + Finsupp.single j (1 : ℕ)) (K.val - I) =
          koszul I (K.val - I) + tauExp (K.val - I) := by
        rw [hkoszul_add_left, htau_of_left]
      have hsum :
          tauExp K.val + koszul (I + Finsupp.single j (1 : ℕ)) (K.val - I) =
            tauExp I + koszul I (K.val - I) + 2 * tauExp (K.val - I) := by
        rw [hτ, hk, Nat.two_mul]
        ac_rfl
      have := hsignR_two (tauExp I + koszul I (K.val - I)) (tauExp (K.val - I))
      rw [← hsum] at this
      simpa [hsignR_mul] using this
    have hsign_right {I : J →₀ ℕ} (hI : I ≤ K.val) :
        signR (tauExp K.val) * signR (koszul I (M0 - I)) *
            (a ⟨I, hadm_of_le hI⟩ : R) =
          signR ((ε j).val * (w : ZMod 2).val) *
            signR (tauExp (K.val - I)) * signR (koszul I (K.val - I)) *
            (a ⟨I, hadm_of_le hI⟩ : R) := by
      by_cases hodd : Odd (w - Finsupp.weight d I)
      · have hz : (a ⟨I, hadm_of_le hI⟩ : R) = 0 :=
          hzero_of_odd a ⟨I, hadm_of_le hI⟩ hodd
        simp [hz]
      · have heven : Even (w - Finsupp.weight d I) :=
          Int.not_odd_iff_even.mp hodd
        have hw : (w : ZMod 2) = (Finsupp.weight d I : ZMod 2) := heven_cast heven
        have hτ : tauExp K.val = tauExp I + tauExp (K.val - I) := htauExp_of_le hI
        have hk : koszul I (M0 - I) =
            koszul I (K.val - I) + extraRight I := by
          rw [hsub_id hI, hkoszul_add_right]
        have hx :
            ((tauExp I + extraRight I : ℕ) : ZMod 2) =
              ((ε j).val * (w : ZMod 2).val : ZMod 2) := by
          rw [hcross]
          rcases hval01 (ε j) with h0 | h1
          · simp [h0]
          · have hεj := hval_eq_one h1
            have hIj : I j = 0 := by
              have hleI : I j ≤ K.val j := hI j
              have hK0 : K.val j = 0 := hKj0 hεj
              omega
            have hsum :
                (∑ t : J, (if t ≠ j then (ε t).val * I t else 0) : ℕ) =
                  ∑ t : J, (ε t).val * I t := by
              refine Fintype.sum_congr _ _ fun t => ?_
              by_cases ht : t = j <;> simp [ht, hIj]
            rw [h1, hsum, Nat.cast_mul, Nat.cast_one, one_mul, hsumε_mod,
              ← hweight_mod, hw]
            simp
        have hnat :
            tauExp K.val + koszul I (M0 - I) =
              (tauExp I + extraRight I) + tauExp (K.val - I) +
                koszul I (K.val - I) := by
          rw [hτ, hk]
          ac_rfl
        have hsgn :
            signR (tauExp K.val + koszul I (M0 - I)) =
              signR ((ε j).val * (w : ZMod 2).val + tauExp (K.val - I) +
                koszul I (K.val - I)) := by
          apply hsignR_mod
          rw [hnat]
          simpa [Nat.cast_add] using hx
        simpa [hsignR_mul] using
          congrArg (fun s : R => s * (a ⟨I, hadm_of_le hI⟩ : R)) hsgn
    have hmatch1 :
        ∑ I ∈ Finset.Iic K.val,
            signR (tauExp K.val) * ((I j + 1 : ℕ) : R) *
              g (I + Finsupp.single j (1 : ℕ)) =
          (conv (w - d j) v (HodgeAtoms.coordinateShiftHomog 𝒜 d ε j w a) b K : R) := by
      rw [hRHS1]
      refine Finset.sum_congr rfl fun I hI => ?_
      simp only [hI, ↓reduceDIte]
      have hle : I ≤ K.val := Finset.mem_Iic.mp hI
      rw [hg_of_le (hplus_le hle)]
      have hkoz :
          koszul (I + Finsupp.single j (1 : ℕ))
              (M0 - (I + Finsupp.single j (1 : ℕ))) =
            koszul (I + Finsupp.single j (1 : ℕ)) (K.val - I) :=
        congrArg (koszul (I + Finsupp.single j (1 : ℕ))) (hsub_plus hle)
      rw [hkoz]
      have hb :
          (b ⟨M0 - (I + Finsupp.single j (1 : ℕ)), fun t ht => by
              rw [Finsupp.tsub_apply]
              exact (Nat.sub_le _ _).trans (hadm t ht)⟩ : R) =
            (b ⟨K.val - I, fun t ht => by
              rw [Finsupp.tsub_apply]
              exact (Nat.sub_le _ _).trans (K.2 t ht)⟩ : R) :=
        hidxR b (hsub_plus hle)
      have ha :
          (a ⟨I + Finsupp.single j (1 : ℕ), hadmM (hplus_le hle)⟩ : R) =
            (a ⟨I + Finsupp.single j (1 : ℕ), hplus_adm hle⟩ : R) :=
        hidxR a rfl
      rw [hb, ha]
      have hsgn := hsign_left hle
      calc
        signR (tauExp K.val) * ((I j + 1 : ℕ) : R) *
            (signR (koszul (I + Finsupp.single j (1 : ℕ)) (K.val - I)) *
              (a ⟨I + Finsupp.single j (1 : ℕ), hplus_adm hle⟩ : R) *
              (b ⟨K.val - I, fun t ht => by
                rw [Finsupp.tsub_apply]
                exact (Nat.sub_le _ _).trans (K.2 t ht)⟩ : R)) =
          (signR (tauExp K.val) *
              signR (koszul (I + Finsupp.single j (1 : ℕ)) (K.val - I))) *
            ((I j + 1 : ℕ) : R) *
            (a ⟨I + Finsupp.single j (1 : ℕ), hplus_adm hle⟩ : R) *
            (b ⟨K.val - I, fun t ht => by
              rw [Finsupp.tsub_apply]
              exact (Nat.sub_le _ _).trans (K.2 t ht)⟩ : R) := by ac_rfl
        _ = (signR (tauExp I) * signR (koszul I (K.val - I))) *
            ((I j + 1 : ℕ) : R) *
            (a ⟨I + Finsupp.single j (1 : ℕ), hplus_adm hle⟩ : R) *
            (b ⟨K.val - I, fun t ht => by
              rw [Finsupp.tsub_apply]
              exact (Nat.sub_le _ _).trans (K.2 t ht)⟩ : R) := by rw [hsgn]
        _ = signR (koszul I (K.val - I)) * signR (tauExp I) *
            ((I j + 1 : ℕ) : R) *
            (a ⟨I + Finsupp.single j (1 : ℕ), hplus_adm hle⟩ : R) *
            (b ⟨K.val - I, fun t ht => by
              rw [Finsupp.tsub_apply]
              exact (Nat.sub_le _ _).trans (K.2 t ht)⟩ : R) := by ac_rfl
    have hmatch2 :
        ∑ I ∈ Finset.Iic K.val,
            signR (tauExp K.val) * (((K.val - I) j + 1 : ℕ) : R) * g I =
          signR ((ε j).val * (w : ZMod 2).val) *
            (conv w (v - d j) a (HodgeAtoms.coordinateShiftHomog 𝒜 d ε j v b) K : R) := by
      rw [hRHS2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun I hI => ?_
      simp only [hI, ↓reduceDIte]
      have hle : I ≤ K.val := Finset.mem_Iic.mp hI
      rw [hg_of_le (hle.trans hK_le_M)]
      have hb :
          (b ⟨M0 - I, fun t ht => by
              rw [Finsupp.tsub_apply]
              exact (Nat.sub_le _ _).trans (hadm t ht)⟩ : R) =
            (b ⟨(K.val - I) + Finsupp.single j (1 : ℕ), hL_adm hle⟩ : R) :=
        hidxR b (hsub_id hle)
      have ha :
          (a ⟨I, hadmM (hle.trans hK_le_M)⟩ : R) =
            (a ⟨I, hadm_of_le hle⟩ : R) :=
        hidxR a rfl
      rw [hb, ha]
      have hs := hsign_right hle
      calc
        signR (tauExp K.val) * (((K.val - I) j + 1 : ℕ) : R) *
            (signR (koszul I (M0 - I)) *
              (a ⟨I, hadm_of_le hle⟩ : R) *
              (b ⟨(K.val - I) + Finsupp.single j (1 : ℕ), hL_adm hle⟩ : R)) =
          (signR (tauExp K.val) * signR (koszul I (M0 - I)) *
              (a ⟨I, hadm_of_le hle⟩ : R)) *
            (((K.val - I) j + 1 : ℕ) : R) *
            (b ⟨(K.val - I) + Finsupp.single j (1 : ℕ), hL_adm hle⟩ : R) := by ac_rfl
        _ = (signR ((ε j).val * (w : ZMod 2).val) *
              signR (tauExp (K.val - I)) * signR (koszul I (K.val - I)) *
              (a ⟨I, hadm_of_le hle⟩ : R)) *
            (((K.val - I) j + 1 : ℕ) : R) *
            (b ⟨(K.val - I) + Finsupp.single j (1 : ℕ), hL_adm hle⟩ : R) := by
          rw [hs]
        _ = signR ((ε j).val * (w : ZMod 2).val) *
            (signR (koszul I (K.val - I)) * signR (tauExp (K.val - I)) *
              (((K.val - I) j + 1 : ℕ) : R) *
              (a ⟨I, hadm_of_le hle⟩ : R) *
              (b ⟨(K.val - I) + Finsupp.single j (1 : ℕ), hL_adm hle⟩ : R)) := by
          ac_rfl
    rw [hLHS_sum, hmatch1, hmatch2]
  · -- inadmissible: the two right-hand sums cancel
    have hε : ε j = 1 := by
      rcases hval01 (ε j) with h0 | h1
      · have hz := hval_eq_zero h0
        have hall : ∀ t : J, ε t = 1 → M0 t ≤ 1 := by
          intro t ht
          have htj : t ≠ j := fun h => by
            subst t
            exact zero_ne_one (hz.symm.trans ht)
          have hMt : M0 t = K.val t := by
            simp [M0, Finsupp.add_apply, Finsupp.single_apply]
            intro hjt
            exact htj hjt.symm
          rw [hMt]
          exact K.property t ht
        exact (hadm hall).elim
      · exact hval_eq_one h1
    have hKj : K.val j = 1 := by
      have hKjle : K.val j ≤ 1 := K.property j hε
      have hM : ¬ M0 j ≤ 1 := by
        intro hle
        apply hadm
        intro t ht
        by_cases htj : t = j
        · subst t
          exact hle
        · have hMt : M0 t = K.val t := by
            simp [M0, Finsupp.add_apply, Finsupp.single_apply]
            intro hjt
            exact htj hjt.symm
          rw [hMt]
          exact K.property t ht
      have := hMj
      omega
    have hLHS0 :
        (HodgeAtoms.coordinateShiftHomog 𝒜 d ε j (w + v) (conv w v a b) K : R) = 0 :=
      hDj_neg (w + v) (conv w v a b) K (by simpa [M0] using hadm)
    have hplus_not {I : J →₀ ℕ} (hI : I ≤ K.val) :
        (∀ t : J, ε t = 1 → (I + Finsupp.single j (1 : ℕ)) t ≤ 1) ↔ I j = 0 := by
      constructor
      · intro h
        have : (I + Finsupp.single j (1 : ℕ)) j ≤ 1 := h j hε
        have : I j + 1 ≤ 1 := by
          simpa [Finsupp.add_apply, Finsupp.single_eq_same] using this
        omega
      · intro hIj t ht
        rw [Finsupp.add_apply, Finsupp.single_apply]
        by_cases htj : j = t
        · subst t
          simp only [↓reduceIte, hIj]
          omega
        · simp only [htj, ↓reduceIte, add_zero]
          exact (hI t).trans (K.property t ht)
    have hL_not {I : J →₀ ℕ} (hI : I ≤ K.val) :
        (∀ t : J, ε t = 1 → ((K.val - I) + Finsupp.single j (1 : ℕ)) t ≤ 1) ↔
          I j = 1 := by
      constructor
      · intro h
        have : ((K.val - I) + Finsupp.single j (1 : ℕ)) j ≤ 1 := h j hε
        have : K.val j - I j + 1 ≤ 1 := by
          simpa [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.tsub_apply] using this
        have : I j ≤ 1 := (hI j).trans (by simp [hKj])
        omega
      · intro hIj t ht
        rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.tsub_apply]
        by_cases htj : j = t
        · subst t
          simp only [↓reduceIte, hKj, hIj]
          omega
        · simp only [htj, ↓reduceIte, add_zero]
          exact (Nat.sub_le _ _).trans (K.property t ht)
    let e : (J →₀ ℕ) → (J →₀ ℕ) := fun I => I + Finsupp.single j (1 : ℕ)
    have he_mem {I : J →₀ ℕ} (hI : I ∈ Finset.Iic K.val) (hIj : I j = 0) :
        e I ∈ Finset.Iic K.val := by
      rw [Finset.mem_Iic] at hI ⊢
      intro t
      change (I + Finsupp.single j (1 : ℕ)) t ≤ K.val t
      rw [Finsupp.add_apply, Finsupp.single_apply]
      by_cases ht : j = t
      · subst t
        simp only [↓reduceIte, hIj, hKj]
        omega
      · simp only [ht, ↓reduceIte, add_zero]
        exact hI t
    have hRHS1 :
        (conv (w - d j) v (HodgeAtoms.coordinateShiftHomog 𝒜 d ε j w a) b K : R) =
          ∑ I ∈ Finset.Iic K.val,
            if hI : I ∈ Finset.Iic K.val then
              if hIj : I j = 0 then
                signR (koszul I (K.val - I)) * signR (tauExp I) *
                  (a ⟨e I, (hplus_not (Finset.mem_Iic.mp hI)).mpr hIj⟩ : R) *
                  (b ⟨K.val - I, fun t ht => by
                    rw [Finsupp.tsub_apply]
                    exact (Nat.sub_le _ _).trans (K.2 t ht)⟩ : R)
              else 0
            else 0 := by
      erw [hconv']
      refine Finset.sum_congr rfl fun I hI => ?_
      simp only [hI, ↓reduceDIte]
      have hle : I ≤ K.val := Finset.mem_Iic.mp hI
      by_cases hIj : I j = 0
      · have had : ∀ t : J, ε t = 1 →
            (I + Finsupp.single j (1 : ℕ)) t ≤ 1 := (hplus_not hle).mpr hIj
        simp only [hIj, ↓reduceDIte]
        erw [hDj_pos w a ⟨I, hadm_of_le hle⟩ had]
        have hmul : ((I j + 1 : ℕ) : R) = 1 := by simp [hIj]
        rw [hmul]
        have ha : (a ⟨I + Finsupp.single j (1 : ℕ), had⟩ : R) =
            (a ⟨e I, (hplus_not (Finset.mem_Iic.mp hI)).mpr hIj⟩ : R) :=
          hidxR a rfl
        rw [ha]
        simp only [mul_one]
        ac_rfl
      · have hnot : ¬ ∀ t : J, ε t = 1 →
            (I + Finsupp.single j (1 : ℕ)) t ≤ 1 := by
          rw [hplus_not hle]; exact hIj
        simp only [hIj, ↓reduceDIte]
        erw [hDj_neg w a ⟨I, hadm_of_le hle⟩ hnot]
        simp
    have hRHS2 :
        (conv w (v - d j) a (HodgeAtoms.coordinateShiftHomog 𝒜 d ε j v b) K : R) =
          ∑ I ∈ Finset.Iic K.val,
            if hI : I ∈ Finset.Iic K.val then
              if hIj : I j = 1 then
                signR (koszul I (K.val - I)) * signR (tauExp (K.val - I)) *
                  (a ⟨I, hadm_of_le (Finset.mem_Iic.mp hI)⟩ : R) *
                  (b ⟨(K.val - I) + Finsupp.single j (1 : ℕ),
                    (hL_not (Finset.mem_Iic.mp hI)).mpr hIj⟩ : R)
              else 0
            else 0 := by
      erw [hconv']
      refine Finset.sum_congr rfl fun I hI => ?_
      simp only [hI, ↓reduceDIte]
      have hle : I ≤ K.val := Finset.mem_Iic.mp hI
      by_cases hIj : I j = 1
      · have had : ∀ t : J, ε t = 1 →
            ((K.val - I) + Finsupp.single j (1 : ℕ)) t ≤ 1 := (hL_not hle).mpr hIj
        have hn : ((K.val - I) j + 1 : ℕ) = 1 := by
          simp [Finsupp.tsub_apply, hKj, hIj]
        simp only [hIj, ↓reduceDIte]
        erw [hDj_pos v b ⟨K.val - I, fun t ht => by
              rw [Finsupp.tsub_apply]
              exact (Nat.sub_le _ _).trans (K.2 t ht)⟩ had, hn]
        simp only [Nat.cast_one, mul_one]
        ac_rfl
      · have hnot : ¬ ∀ t : J, ε t = 1 →
            ((K.val - I) + Finsupp.single j (1 : ℕ)) t ≤ 1 := by
          rw [hL_not hle]; exact hIj
        simp only [hIj, ↓reduceDIte]
        erw [hDj_neg v b ⟨K.val - I, fun t ht => by
              rw [Finsupp.tsub_apply]
              exact (Nat.sub_le _ _).trans (K.2 t ht)⟩ hnot]
        simp
    rw [hLHS0, hRHS1, hRHS2, eq_comm]
    let t0 : (J →₀ ℕ) → R := fun I =>
      if hI : I ∈ Finset.Iic K.val then
        if hIj : I j = 0 then
          signR (koszul I (K.val - I)) * signR (tauExp I) *
            (a ⟨e I, (hplus_not (Finset.mem_Iic.mp hI)).mpr hIj⟩ : R) *
            (b ⟨K.val - I, fun t ht => by
              rw [Finsupp.tsub_apply]
              exact (Nat.sub_le _ _).trans (K.2 t ht)⟩ : R)
        else 0
      else 0
    let t1 : (J →₀ ℕ) → R := fun I =>
      if hI : I ∈ Finset.Iic K.val then
        if hIj : I j = 1 then
          signR (koszul I (K.val - I)) * signR (tauExp (K.val - I)) *
            (a ⟨I, hadm_of_le (Finset.mem_Iic.mp hI)⟩ : R) *
            (b ⟨(K.val - I) + Finsupp.single j (1 : ℕ),
              (hL_not (Finset.mem_Iic.mp hI)).mpr hIj⟩ : R)
        else 0
      else 0
    change (∑ I ∈ Finset.Iic K.val, t0 I) +
      signR ((ε j).val * (w : ZMod 2).val) *
        (∑ I ∈ Finset.Iic K.val, t1 I) = 0
    let s0 := (Finset.Iic K.val).filter (fun I : J →₀ ℕ => I j = 0)
    let s1 := (Finset.Iic K.val).filter (fun I : J →₀ ℕ => I j = 1)
    have ht0s : ∑ I ∈ Finset.Iic K.val, t0 I = ∑ I ∈ s0, t0 I := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro I hI hnot
      have hne : I j ≠ 0 := fun h => hnot (Finset.mem_filter.mpr ⟨hI, h⟩)
      dsimp [t0]
      rw [dite_eq_left hI, dite_eq_right hne]
    have ht1s : ∑ I ∈ Finset.Iic K.val, t1 I = ∑ I ∈ s1, t1 I := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro I hI hnot
      have hne : I j ≠ 1 := fun h => hnot (Finset.mem_filter.mpr ⟨hI, h⟩)
      dsimp [t1]
      rw [dite_eq_left hI, dite_eq_right hne]
    have himg : s1 = s0.image e := by
      ext A
      constructor
      · intro hA
        have hAK : A ∈ Finset.Iic K.val := (Finset.mem_filter.mp hA).1
        have hA1 : A j = 1 := (Finset.mem_filter.mp hA).2
        refine Finset.mem_image.mpr ⟨A - Finsupp.single j (1 : ℕ), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨?_, ?_⟩
          · rw [Finset.mem_Iic]
            intro t
            have hAt : A t ≤ K.val t := (Finset.mem_Iic.mp hAK) t
            rw [Finsupp.tsub_apply, Finsupp.single_apply]
            by_cases ht : j = t
            · subst t
              simp [hA1, hKj]
            · simp only [ht, ↓reduceIte, tsub_zero]
              exact hAt
          · simp [Finsupp.tsub_apply, Finsupp.single_eq_same, hA1]
        · have hle : Finsupp.single j (1 : ℕ) ≤ A := by
            intro t
            rw [Finsupp.single_apply]
            split_ifs with ht
            · subst t
              simp [hA1]
            · exact Nat.zero_le _
          exact tsub_add_cancel_of_le hle
      · intro hA
        rcases Finset.mem_image.mp hA with ⟨I, hI, rfl⟩
        have hIK : I ∈ Finset.Iic K.val := (Finset.mem_filter.mp hI).1
        have hI0 : I j = 0 := (Finset.mem_filter.mp hI).2
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · rw [Finset.mem_Iic]
          intro t
          change (I + Finsupp.single j (1 : ℕ)) t ≤ K.val t
          rw [Finsupp.add_apply, Finsupp.single_apply]
          by_cases ht : j = t
          · subst t
            simp [hI0, hKj]
          · simp only [ht, ↓reduceIte, add_zero]
            exact (Finset.mem_Iic.mp hIK) t
        · simp [e, Finsupp.add_apply, Finsupp.single_eq_same, hI0]
    have hre : ∑ I ∈ s1, t1 I = ∑ I ∈ s0, t1 (e I) := by
      rw [himg, Finset.sum_image]
      intro x _ y _ hxy
      simpa [e, add_tsub_cancel_right] using
        congrArg (fun z : J →₀ ℕ => z - Finsupp.single j (1 : ℕ)) hxy
    rw [ht0s, ht1s, hre, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun I hIs0 => ?_
    have hIic : I ∈ Finset.Iic K.val := (Finset.mem_filter.mp hIs0).1
    have hIj : I j = 0 := (Finset.mem_filter.mp hIs0).2
    have hle : I ≤ K.val := Finset.mem_Iic.mp hIic
    have heI : e I ∈ Finset.Iic K.val := he_mem hIic hIj
    have hej : (e I) j = 1 := by
      simp [e, Finsupp.add_apply, Finsupp.single_eq_same, hIj]
    have hKe : K.val - e I + Finsupp.single j (1 : ℕ) = K.val - I := by
      ext t
      dsimp [e]
      simp only [Finsupp.single_apply]
      have hIt : I t ≤ K.val t := hle t
      by_cases ht : j = t
      · subst t
        simp only [↓reduceIte, hIj, hKj]
        omega
      · simp only [ht, ↓reduceIte]
        omega
    dsimp [t0, t1]
    rw [dite_eq_left hIic, dite_eq_left hIj, dite_eq_left heI, dite_eq_left hej]
    have hb :
        (b ⟨(K.val - e I) + Finsupp.single j (1 : ℕ),
          (hL_not (Finset.mem_Iic.mp heI)).mpr hej⟩ : R) =
          (b ⟨K.val - I, fun t ht => by
            rw [Finsupp.tsub_apply]
            exact (Nat.sub_le _ _).trans (K.2 t ht)⟩ : R) :=
      hidxR b hKe
    rw [hb]
    by_cases hodd : Odd (w - Finsupp.weight d (e I))
    · have hz : (a ⟨e I, (hplus_not hle).mpr hIj⟩ : R) = 0 :=
        hzero_of_odd a ⟨e I, (hplus_not hle).mpr hIj⟩ hodd
      simp [hz]
    · have heven : Even (w - Finsupp.weight d (e I)) :=
        Int.not_odd_iff_even.mp hodd
      have hw : (w : ZMod 2) = (Finsupp.weight d (e I) : ZMod 2) := heven_cast heven
      have hwgt : Finsupp.weight d (e I) = Finsupp.weight d I + d j := by
        dsimp [e]
        rw [map_add, Finsupp.weight_single, one_nsmul]
      have hwI : (w : ZMod 2) = (Finsupp.weight d I : ZMod 2) + ε j := by
        rw [hw, hwgt, Int.cast_add, degreeParity]
      have hε1 : (ε j : ZMod 2) = 1 := by simp [hε]
      have hwI' : (Finsupp.weight d I : ZMod 2) = (w : ZMod 2) + 1 := by
        have : (w : ZMod 2) = (Finsupp.weight d I : ZMod 2) + 1 := by
          simpa [hε1] using hwI
        rw [this, add_assoc]
        rw [show (1 : ZMod 2) + 1 = 0 from rfl, add_zero]
      have hk : koszul (e I) (K.val - e I) =
          koszul I (K.val - e I) + tauExp (K.val - e I) := by
        dsimp [e]
        rw [hkoszul_add_left, htau_of_left]
      have hk2 : koszul I (K.val - I) =
          koszul I (K.val - e I) + extraRight I := by
        have : K.val - I = (K.val - e I) + Finsupp.single j (1 : ℕ) := hKe.symm
        rw [this, hkoszul_add_right]
      have hsum :
          (∑ t : J, (if t ≠ j then (ε t).val * I t else 0) : ℕ) =
            ∑ t : J, (ε t).val * I t := by
        refine Fintype.sum_congr _ _ fun t => ?_
        by_cases ht : t = j <;> simp [ht, hIj]
      have hx : ((tauExp I + extraRight I : ℕ) : ZMod 2) =
          (Finsupp.weight d I : ZMod 2) := by
        rw [hcross, hsum, Nat.cast_mul]
        simp [hε, ZMod.val_one, Nat.cast_one, one_mul, hsumε_mod, hweight_mod]
      have hwsign : ((ε j).val * (w : ZMod 2).val : ZMod 2) = (w : ZMod 2) := by
        simp [hε, ZMod.val_one]
      have h1mod :
          ((koszul (e I) (K.val - e I) + tauExp (K.val - e I) : ℕ) : ZMod 2) =
            ((koszul I (K.val - e I) : ℕ) : ZMod 2) := by
        rw [hk]
        have htwice :
            ((tauExp (K.val - e I) + tauExp (K.val - e I) : ℕ) : ZMod 2) = 0 := by
          have h2 : tauExp (K.val - e I) + tauExp (K.val - e I) =
              2 * tauExp (K.val - e I) := by rw [Nat.two_mul]
          rw [h2, Nat.cast_mul]
          have : (2 : ZMod 2) = 0 := rfl
          simp [this]
        simp only [Nat.cast_add] at htwice
        rw [Nat.cast_add, Nat.cast_add, add_assoc, htwice, add_zero]
      have h0mod :
          ((koszul I (K.val - I) + tauExp I : ℕ) : ZMod 2) =
            ((koszul I (K.val - e I) : ℕ) : ZMod 2) + (w : ZMod 2) + 1 := by
        rw [hk2, Nat.cast_add, Nat.cast_add]
        have hx' : ((extraRight I : ℕ) : ZMod 2) + ((tauExp I : ℕ) : ZMod 2) =
            (w : ZMod 2) + 1 := by
          have hcomm : extraRight I + tauExp I = tauExp I + extraRight I :=
            add_comm _ _
          have hx2 : ((extraRight I + tauExp I : ℕ) : ZMod 2) =
              (w : ZMod 2) + 1 := by
            rw [hcomm, hx, hwI']
          simpa [Nat.cast_add] using hx2
        rw [add_assoc, hx', add_assoc]
      have hdiff :
          ((koszul (e I) (K.val - e I) + tauExp (K.val - e I) : ℕ) : ZMod 2) =
            ((koszul I (K.val - I) + tauExp I : ℕ) : ZMod 2) +
              ((ε j).val * (w : ZMod 2).val : ZMod 2) + 1 := by
        rw [h1mod, h0mod, hwsign]
        ring_nf
        simp only [show (2 : ZMod 2) = 0 from rfl, mul_zero, zero_add, add_zero]
      have hsgn :
          signR (koszul I (K.val - I) + tauExp I) +
            signR ((ε j).val * (w : ZMod 2).val) *
              signR (koszul (e I) (K.val - e I) + tauExp (K.val - e I)) = 0 := by
        have hpow := hsignR_mod
            (koszul (e I) (K.val - e I) + tauExp (K.val - e I))
            (koszul I (K.val - I) + tauExp I +
              (ε j).val * (w : ZMod 2).val + 1)
            (by simpa [Nat.cast_add] using hdiff)
        rw [hpow]
        simp only [hsignR_mul]
        have hone : signR 1 = -1 := by simp [signR]
        rw [hone]
        have hsquare : signR ((ε j).val * (w : ZMod 2).val) *
            signR ((ε j).val * (w : ZMod 2).val) = 1 := by
          rw [← hsignR_mul]
          rw [← Nat.two_mul, ← zero_add (2 * ((ε j).val * (w : ZMod 2).val)),
            hsignR_two]
          simp [signR]
        calc
          _ = signR (koszul I (K.val - I)) * signR (tauExp I) *
            (1 - signR ((ε j).val * (w : ZMod 2).val) *
              signR ((ε j).val * (w : ZMod 2).val)) := by ring
          _ = 0 := by rw [hsquare]; ring
      have hfactor := congrArg (fun s : R => s *
          (a ⟨e I, (hplus_not hle).mpr hIj⟩ : R) *
          (b ⟨K.val - I, fun t ht => by
            rw [Finsupp.tsub_apply]
            exact (Nat.sub_le _ _).trans (K.2 t ht)⟩ : R)) hsgn
      simp only [hsignR_mul, zero_mul] at hfactor
      convert hfactor using 1; ring
