module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

open IsLocalRing

namespace HodgeAtoms

/-- Finite-level consequences of `Â ≅ k[[u,v]]/(uv)` for a Noetherian local ring `A`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.two_branches_and_residue_maps.completion_node_facts"]
theorem completion_node_facts {k A : Type*} [Field k] [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A]
    (e : AdicCompletion (maximalIdeal A) A ≃+*
      (MvPowerSeries (Fin 2) k ⧸ Ideal.span
        ({MvPowerSeries.X (σ := Fin 2) (R := k) 0 * MvPowerSeries.X (σ := Fin 2) (R := k) 1} :
          Set (MvPowerSeries (Fin 2) k)))) :
    (∃ s : ℕ, ∀ N : ℕ, ∃ a b : A, a ∉ maximalIdeal A ^ s ∧ b ∉ maximalIdeal A ^ s ∧
      a * b ∈ maximalIdeal A ^ N) ∧
    (∀ (s : ℕ) (a b c : A), a ∉ maximalIdeal A ^ s → b ∉ maximalIdeal A ^ s →
      c ∉ maximalIdeal A ^ s → a * b ∉ maximalIdeal A ^ (2 * s) ∨
        a * c ∉ maximalIdeal A ^ (2 * s) ∨ b * c ∉ maximalIdeal A ^ (2 * s)) ∧
    (∃ w ∈ maximalIdeal A, maximalIdeal A ^ 2 ≤ Ideal.span {w}) := by
  classical
  set m := maximalIdeal A with hm
  set I : Ideal (MvPowerSeries (Fin 2) k) := Ideal.span
    ({MvPowerSeries.X (σ := Fin 2) (R := k) 0 * MvPowerSeries.X (σ := Fin 2) (R := k) 1} :
      Set (MvPowerSeries (Fin 2) k)) with hI
  let π : MvPowerSeries (Fin 2) k →+* MvPowerSeries (Fin 2) k ⧸ I := Ideal.Quotient.mk I
  -- the two axis restrictions
  have hψ : ∀ i : Fin 2, ∃ ψ : MvPowerSeries (Fin 2) k →+* PowerSeries k,
      ∀ (f : MvPowerSeries (Fin 2) k) (n : ℕ),
        PowerSeries.coeff n (ψ f) = MvPowerSeries.coeff (Finsupp.single i n) f := by
    intro i
    refine ⟨{ toFun := fun f => PowerSeries.mk fun n => MvPowerSeries.coeff (Finsupp.single i n) f
              map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ },
      fun f n => by
        change PowerSeries.coeff n (PowerSeries.mk fun n =>
          MvPowerSeries.coeff (Finsupp.single i n) f) = _
        exact PowerSeries.coeff_mk _ _⟩
    · ext n
      by_cases hn : n = 0 <;> simp [PowerSeries.coeff_one, MvPowerSeries.coeff_one, hn]
    · intro f g
      ext n
      simp [PowerSeries.coeff_mul, MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single]
    · ext n; simp
    · intro f g; ext n; simp
  choose ψ hψc using hψ
  have hψX : ∀ i, ψ i (MvPowerSeries.X i) = PowerSeries.X := by
    intro i
    ext n
    rw [hψc, MvPowerSeries.coeff_X, PowerSeries.coeff_X]
    by_cases hn : n = 1
    · simp [hn]
    · have : Finsupp.single i n ≠ Finsupp.single i 1 := fun h =>
        hn (Finsupp.single_injective i h)
      simp [hn, this]
  have hψX' : ∀ i j, i ≠ j → ψ i (MvPowerSeries.X j) = 0 := by
    intro i j hij
    ext n
    have hne : Finsupp.single i n ≠ Finsupp.single j 1 := by
      intro h
      have := DFunLike.congr_fun h j
      simp [hij] at this
    rw [hψc, MvPowerSeries.coeff_X]
    simp [hne]
  have hψI : ∀ i, ∀ a ∈ I, ψ i a = 0 := by
    intro i a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    have h01 : ψ i (MvPowerSeries.X 0 * MvPowerSeries.X 1) = 0 := by
      rw [map_mul]
      by_cases hi : i = 0
      · rw [hψX' i 1 (by simp [hi]), mul_zero]
      · rw [hψX' i 0 hi, zero_mul]
    rw [map_mul, h01, mul_zero]
  let ψb : ∀ i, (MvPowerSeries (Fin 2) k ⧸ I) →+* PowerSeries k := fun i =>
    Ideal.Quotient.lift I (ψ i) (hψI i)
  have hψb : ∀ i f, ψb i (π f) = ψ i f := fun i f => Ideal.Quotient.lift_mk _ _ _
  -- decomposition of a series vanishing to order `s` on both axes
  have hdecomp : ∀ (s : ℕ) (f : MvPowerSeries (Fin 2) k), 0 < s →
      (∀ j < s, MvPowerSeries.coeff (Finsupp.single 0 j) f = 0) →
      (∀ j < s, MvPowerSeries.coeff (Finsupp.single 1 j) f = 0) →
      ∃ g0 g1 h : MvPowerSeries (Fin 2) k,
        f = (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k) ^ s * g0 +
          (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) k) ^ s * g1 +
          (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k) *
            (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) k) * h := by
    intro s f hs h0 h1
    let A0 : MvPowerSeries (Fin 2) k := fun m => if m 1 = 0 then MvPowerSeries.coeff m f else 0
    let B0 : MvPowerSeries (Fin 2) k := fun m => if m 0 = 0 then MvPowerSeries.coeff m f else 0
    have hA0c : ∀ m, MvPowerSeries.coeff m A0 = if m 1 = 0 then MvPowerSeries.coeff m f else 0 :=
      fun m => rfl
    have hB0c : ∀ m, MvPowerSeries.coeff m B0 = if m 0 = 0 then MvPowerSeries.coeff m f else 0 :=
      fun m => rfl
    have hzero : MvPowerSeries.coeff 0 f = 0 := by simpa using h0 0 hs
    have hax0 : ∀ m : Fin 2 →₀ ℕ, m 1 = 0 → Finsupp.single 0 (m 0) = m := by
      intro m h; ext i; fin_cases i <;> simp [h]
    have hax1 : ∀ m : Fin 2 →₀ ℕ, m 0 = 0 → Finsupp.single 1 (m 1) = m := by
      intro m h; ext i; fin_cases i <;> simp [h]
    have hA : (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k) ^ s ∣ A0 :=
      MvPowerSeries.X_pow_dvd_iff.2 fun m hm => by
        rw [hA0c]
        split_ifs with h
        · have := h0 (m 0) hm
          rwa [hax0 m h] at this
        · rfl
    have hB : (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) k) ^ s ∣ B0 :=
      MvPowerSeries.X_pow_dvd_iff.2 fun m hm => by
        rw [hB0c]
        split_ifs with h
        · have := h1 (m 1) hm
          rwa [hax1 m h] at this
        · rfl
    obtain ⟨W, hW⟩ : ∃ W, W = f - A0 - B0 := ⟨_, rfl⟩
    have hWc : ∀ m, MvPowerSeries.coeff m W = MvPowerSeries.coeff m f -
        (if m 1 = 0 then MvPowerSeries.coeff m f else 0) -
        (if m 0 = 0 then MvPowerSeries.coeff m f else 0) := by
      intro m; rw [hW, map_sub, map_sub, hA0c, hB0c]
    have hzm : ∀ m : Fin 2 →₀ ℕ, m 0 = 0 → m 1 = 0 → MvPowerSeries.coeff m f = 0 := by
      intro m h h'
      have : m = 0 := by ext i; fin_cases i <;> simp [h, h']
      rw [this]; exact hzero
    have hW0v : ∀ m : Fin 2 →₀ ℕ, m 0 = 0 → MvPowerSeries.coeff m W = 0 := by
      intro m hm
      rw [hWc]
      by_cases h : m 1 = 0
      · simp [hm, h, hzm m hm h]
      · simp [hm, h]
    have hW1v : ∀ m : Fin 2 →₀ ℕ, m 1 = 0 → MvPowerSeries.coeff m W = 0 := by
      intro m hm
      rw [hWc]
      by_cases h : m 0 = 0
      · simp [hm, h, hzm m h hm]
      · simp [hm, h]
    obtain ⟨W', hW'⟩ : (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k) ∣ W :=
      MvPowerSeries.X_dvd_iff.2 hW0v
    have hW'1 : (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) k) ∣ W' :=
      MvPowerSeries.X_dvd_iff.2 fun m hm => by
        have := hW1v (Finsupp.single 0 1 + m) (by simp [hm])
        rw [hW', MvPowerSeries.X_def, MvPowerSeries.coeff_add_monomial_mul, one_mul] at this
        exact this
    obtain ⟨h', hh'⟩ := hW'1
    obtain ⟨g0, hg0⟩ := hA
    obtain ⟨g1, hg1⟩ := hB
    refine ⟨g0, g1, h', ?_⟩
    have hf : f = A0 + B0 + W := by rw [hW]; ring
    rw [hf, hg0, hg1, hW', hh']
    ring
  have hlocal : IsLocalRing (AdicCompletion m A) :=
    AdicCompletion.isLocalRing_of_fg (IsNoetherian.noetherian m)
  let ι : A →+* AdicCompletion m A := algebraMap A (AdicCompletion m A)
  have hevι : ∀ (n : ℕ) (a : A), AdicCompletion.evalₐ m n (ι a) = Ideal.Quotient.mk (m ^ n) a :=
    fun n a => (AdicCompletion.evalₐ m n).commutes a
  have hmax : maximalIdeal (AdicCompletion m A) = Ideal.map ι m :=
    AdicCompletion.maximalIdeal_eq_map
  have hevpow : ∀ (n : ℕ) (x : AdicCompletion m A), x ∈ maximalIdeal (AdicCompletion m A) →
      AdicCompletion.evalₐ m n (x ^ n) = 0 := by
    intro n x hx
    have h1 : x ^ n ∈ Ideal.map ι (m ^ n) := by
      rw [Ideal.map_pow, ← hmax]
      exact Ideal.pow_mem_pow hx n
    have h2 : Ideal.map ι (m ^ n) ≤ RingHom.ker (AdicCompletion.evalₐ m n) := by
      refine Ideal.map_le_iff_le_comap.2 fun y hy => ?_
      simp only [Ideal.mem_comap, RingHom.mem_ker]
      rw [hevι]
      exact Ideal.Quotient.eq_zero_iff_mem.2 hy
    exact h2 h1
  have hιm : ∀ a ∈ m, ι a ∈ maximalIdeal (AdicCompletion m A) := fun a ha =>
    hmax ▸ Ideal.mem_map_of_mem ι ha
  have hlift : ∀ x : AdicCompletion m A, ∃ f : ℕ → A,
      (∀ n, AdicCompletion.evalₐ m n x = Ideal.Quotient.mk (m ^ n) (f n)) ∧
      ∀ s M, s ≤ M → f M ∈ m ^ s → f s ∈ m ^ s := by
    intro x
    obtain ⟨f, rfl⟩ := AdicCompletion.mk_surjective m A x
    refine ⟨f.1, fun n => AdicCompletion.evalₐ_mk m n f, fun s M hsM hf => ?_⟩
    have h := SModEq.sub_mem.1 (f.2 hsM)
    simp only [smul_eq_mul, Ideal.mul_top] at h
    have := Ideal.add_mem _ h hf
    simpa using this
  have hzero : ∀ x : AdicCompletion m A, (∀ n, AdicCompletion.evalₐ m n x = 0) → x = 0 := by
    intro x hx
    obtain ⟨f, rfl⟩ := AdicCompletion.mk_surjective m A x
    refine AdicCompletion.mk_zero_of m A f ⟨0, fun n _ => ⟨n, le_rfl, n, le_rfl, ?_⟩⟩
    have := hx n
    rw [AdicCompletion.evalₐ_mk] at this
    simpa using Ideal.Quotient.eq_zero_iff_mem.1 this
  let x : Fin 2 → AdicCompletion m A := fun i => e.symm (π (MvPowerSeries.X i))
  have hπX : ∀ i, ψb i (π (MvPowerSeries.X i)) = PowerSeries.X := fun i => by
    rw [hψb, hψX]
  have hx_ne : ∀ i, x i ≠ 0 := by
    intro i h
    have h2 : π (MvPowerSeries.X i) = 0 := by simpa [x] using h
    have h3 := hπX i
    rw [h2, map_zero] at h3
    exact PowerSeries.X_ne_zero h3.symm
  have hπ01 : π (MvPowerSeries.X 0) * π (MvPowerSeries.X 1) = 0 := by
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have hx01 : x 0 * x 1 = 0 := by
    simp only [x]
    rw [← map_mul, hπ01, map_zero]
  have hxmax : ∀ i, x i ∈ maximalIdeal (AdicCompletion m A) := by
    intro i
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have hu2 : IsUnit (π (MvPowerSeries.X i)) := by simpa [x] using hu.map e
    have hu3 := hu2.map (ψb i)
    rw [hπX] at hu3
    exact PowerSeries.prime_X.not_isUnit hu3
  let Φ : Fin 2 → A →+* PowerSeries k := fun i => (ψb i).comp ((e : _ →+* _).comp ι)
  have hconst : ∀ a ∈ m, ∃ f, e (ι a) = π f ∧ MvPowerSeries.constantCoeff f = 0 := by
    intro a ha
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (e (ι a))
    refine ⟨f, hf.symm, ?_⟩
    by_contra hne
    have hu : IsUnit f := MvPowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 hne)
    have hu2 : IsUnit (e (ι a)) := hf ▸ hu.map (Ideal.Quotient.mk I)
    have hu3 : IsUnit (ι a) := by simpa using hu2.map e.symm
    exact (IsLocalRing.mem_maximalIdeal _).1 (hιm a ha) hu3
  have hΦm : ∀ i, ∀ a ∈ m, PowerSeries.X ∣ Φ i a := by
    intro i a ha
    obtain ⟨f, hf, hc⟩ := hconst a ha
    change PowerSeries.X ∣ ψb i (e (ι a))
    rw [hf, hψb, PowerSeries.X_dvd_iff]
    have := hψc i f 0
    simpa [hc] using this
  have hΦpow : ∀ i (n : ℕ), ∀ a ∈ m ^ n, PowerSeries.X ^ n ∣ Φ i a := by
    intro i n a ha
    have hle : m ≤ Ideal.comap (Φ i) (Ideal.span {PowerSeries.X}) := fun a ha =>
      Ideal.mem_span_singleton.2 (hΦm i a ha)
    have h1 := Ideal.pow_right_mono hle n ha
    have h2 := Ideal.le_comap_pow (Φ i) n h1
    rwa [Ideal.mem_comap, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h2
  have hconv : ∀ (s : ℕ) (a : A), PowerSeries.X ^ s ∣ Φ 0 a → PowerSeries.X ^ s ∣ Φ 1 a →
      a ∈ m ^ s := by
    intro s a h0 h1
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (e (ι a))
    have hΦf : ∀ i, Φ i a = ψ i f := fun i => by
      change ψb i (e (ι a)) = _
      rw [← hf]
      exact hψb i f
    rw [hΦf] at h0 h1
    have h0' : ∀ j < s, MvPowerSeries.coeff (Finsupp.single 0 j) f = 0 := fun j hj => by
      rw [← hψc]
      exact PowerSeries.X_pow_dvd_iff.1 h0 j hj
    have h1' : ∀ j < s, MvPowerSeries.coeff (Finsupp.single 1 j) f = 0 := fun j hj => by
      rw [← hψc]
      exact PowerSeries.X_pow_dvd_iff.1 h1 j hj
    obtain ⟨g0, g1, h, hfe⟩ := hdecomp s f hs h0' h1'
    have hιa : ι a = x 0 ^ s * e.symm (π g0) + x 1 ^ s * e.symm (π g1) := by
      have h2 : e (ι a) = π (MvPowerSeries.X 0) ^ s * π g0 + π (MvPowerSeries.X 1) ^ s * π g1 := by
        rw [← hf]
        change π f = _
        rw [hfe]
        simp only [map_add, map_mul, map_pow]
        rw [hπ01]
        ring
      apply e.injective
      rw [h2]
      simp [x]
    have h3 : AdicCompletion.evalₐ m s (ι a) = 0 := by
      rw [hιa, map_add, map_mul, map_mul, hevpow s _ (hxmax 0), hevpow s _ (hxmax 1)]
      simp
    rw [hevι] at h3
    exact Ideal.Quotient.eq_zero_iff_mem.1 h3
  have hmul : ∀ (s : ℕ) (i : Fin 2) (a b : A), ¬ PowerSeries.X ^ s ∣ Φ i a →
      ¬ PowerSeries.X ^ s ∣ Φ i b → a * b ∉ m ^ (2 * s) := by
    intro s i a b ha hb hab
    have h := hΦpow i (2 * s) _ hab
    rw [map_mul] at h
    rw [pow_dvd_iff_le_emultiplicity] at ha hb h
    rw [emultiplicity_mul PowerSeries.prime_X] at h
    push Not at ha hb
    generalize emultiplicity PowerSeries.X (Φ i a) = α at *
    generalize emultiplicity PowerSeries.X (Φ i b) = β at *
    lift α to ℕ using ne_top_of_lt ha
    lift β to ℕ using ne_top_of_lt hb
    norm_cast at *
    omega
  refine ⟨?_, ?_, ?_⟩
  · have hne : ∀ y : AdicCompletion m A, y ≠ 0 → ∃ n, AdicCompletion.evalₐ m n y ≠ 0 := by
      intro y hy
      by_contra hcon
      push Not at hcon
      exact hy (hzero y hcon)
    obtain ⟨n0, hn0⟩ := hne _ (hx_ne 0)
    obtain ⟨n1, hn1⟩ := hne _ (hx_ne 1)
    obtain ⟨f0, hf0, hf0c⟩ := hlift (x 0)
    obtain ⟨f1, hf1, hf1c⟩ := hlift (x 1)
    refine ⟨max n0 n1, fun N => ⟨f0 (max N (max n0 n1)), f1 (max N (max n0 n1)), ?_, ?_, ?_⟩⟩
    · intro h
      have h' := Ideal.pow_le_pow_right (le_max_left n0 n1) h
      have h2 := hf0c n0 _ ((le_max_left n0 n1).trans (le_max_right _ _)) h'
      exact hn0 (by rw [hf0]; exact Ideal.Quotient.eq_zero_iff_mem.2 h2)
    · intro h
      have h' := Ideal.pow_le_pow_right (le_max_right n0 n1) h
      have h2 := hf1c n1 _ ((le_max_right n0 n1).trans (le_max_right _ _)) h'
      exact hn1 (by rw [hf1]; exact Ideal.Quotient.eq_zero_iff_mem.2 h2)
    · have h := congrArg (AdicCompletion.evalₐ m (max N (max n0 n1))) hx01
      rw [map_mul, hf0, hf1, map_zero, ← map_mul] at h
      exact Ideal.pow_le_pow_right (le_max_left _ _) (Ideal.Quotient.eq_zero_iff_mem.1 h)
  · intro s a b c ha hb hc
    have hsel : ∀ y, y ∉ m ^ s → ∃ i, ¬ PowerSeries.X ^ s ∣ Φ i y := by
      intro y hy
      by_contra hcon
      push Not at hcon
      exact hy (hconv s y (hcon 0) (hcon 1))
    obtain ⟨i, hi⟩ := hsel a ha
    obtain ⟨j, hj⟩ := hsel b hb
    obtain ⟨l, hl⟩ := hsel c hc
    by_cases hij : i = j
    · subst hij
      exact Or.inl (hmul s i a b hi hj)
    by_cases hil : i = l
    · subst hil
      exact Or.inr (Or.inl (hmul s i a c hi hl))
    have hjl : j = l := by omega
    subst hjl
    exact Or.inr (Or.inr (hmul s j b c hj hl))
  · obtain ⟨fw, hfw, -⟩ := hlift (x 0 + x 1)
    have hwmax : x 0 + x 1 ∈ maximalIdeal (AdicCompletion m A) :=
      Ideal.add_mem _ (hxmax 0) (hxmax 1)
    have hw : fw 3 ∈ m := by
      have h3 := hevpow 3 _ hwmax
      rw [map_pow, hfw 3, ← map_pow] at h3
      have h4 : fw 3 ^ 3 ∈ m ^ 3 := Ideal.Quotient.eq_zero_iff_mem.1 h3
      exact (inferInstance : m.IsPrime).mem_of_pow_mem 3 (Ideal.pow_le_self (by norm_num) h4)
    refine ⟨fw 3, hw, ?_⟩
    have hJ : m ≤ Ring.jacobson A := by
      rw [← Ideal.jacobson_bot]
      exact IsLocalRing.maximalIdeal_le_jacobson ⊥
    refine Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian _) hJ ?_
    rw [pow_two]
    refine Ideal.mul_le.2 fun z1 hz1 z2 hz2 => ?_
    obtain ⟨f1, hf1, hc1⟩ := hconst z1 hz1
    obtain ⟨f2, hf2, hc2⟩ := hconst z2 hz2
    have hax : ∀ (f : MvPowerSeries (Fin 2) k), MvPowerSeries.constantCoeff f = 0 →
        ∀ i : Fin 2, ∀ j < 1, MvPowerSeries.coeff (Finsupp.single i j) f = 0 := by
      intro f hf i j hj
      obtain rfl : j = 0 := by omega
      simpa using hf
    obtain ⟨g1, g1', h1, he1⟩ := hdecomp 1 f1 one_pos (hax f1 hc1 0) (hax f1 hc1 1)
    obtain ⟨g2, g2', h2, he2⟩ := hdecomp 1 f2 one_pos (hax f2 hc2 0) (hax f2 hc2 1)
    have hprod : e (ι (z1 * z2)) = (π (MvPowerSeries.X 0) + π (MvPowerSeries.X 1)) *
        (π (MvPowerSeries.X 0) * π g1 * π g2 + π (MvPowerSeries.X 1) * π g1' * π g2') := by
      rw [map_mul, map_mul, hf1, hf2, he1, he2]
      simp only [pow_one, map_add, map_mul]
      generalize π (MvPowerSeries.X 0) = u at *
      generalize π (MvPowerSeries.X 1) = v at *
      generalize π g1 = a1 at *
      generalize π g1' = b1 at *
      generalize π h1 = c1 at *
      generalize π g2 = a2 at *
      generalize π g2' = b2 at *
      generalize π h2 = c2 at *
      linear_combination (a1 * b2 + u * a1 * c2 + b1 * a2 + v * b1 * c2 + u * c1 * a2 +
        v * c1 * b2 + u * v * c1 * c2 - b1 * b2 - a1 * a2) * hπ01
    obtain ⟨fG, hfG, -⟩ := hlift (e.symm
      (π (MvPowerSeries.X 0) * π g1 * π g2 + π (MvPowerSeries.X 1) * π g1' * π g2'))
    have hι : ι (z1 * z2) = (x 0 + x 1) * e.symm
        (π (MvPowerSeries.X 0) * π g1 * π g2 + π (MvPowerSeries.X 1) * π g1' * π g2') := by
      apply e.injective
      rw [hprod]
      simp [x]
    have h3 : Ideal.Quotient.mk (m ^ 3) (z1 * z2) = Ideal.Quotient.mk (m ^ 3) (fw 3 * fG 3) := by
      rw [← hevι, hι, map_mul, hfw 3, hfG 3, map_mul]
    have hmem : z1 * z2 - fw 3 * fG 3 ∈ m ^ 3 := Ideal.Quotient.eq.1 h3
    have hsplit : z1 * z2 = fw 3 * fG 3 + (z1 * z2 - fw 3 * fG 3) := by ring
    rw [hsplit]
    refine Submodule.add_mem_sup (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)) ?_
    have hpow : m ^ 3 = m • (m * m) := by
      rw [smul_eq_mul]
      ring
    rwa [hpow] at hmem

end HodgeAtoms
