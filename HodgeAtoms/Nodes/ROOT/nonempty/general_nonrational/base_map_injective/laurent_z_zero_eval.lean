module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Analysis.Complex.Basic
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public section

open scoped DirectSum BigOperators Classical

namespace HodgeAtoms

open BlowupCoefficientRings

/-- The evaluation `z ↦ 0`, `a ↦ T^{m₀}` for any presentation of a graded Laurent completion with
`deg z = 2` and `deg a` equal to `-1` or `-2`. -/
private theorem laurentPresentation_zZeroEval {degA : ℤ} (hdegA : degA = -2 ∨ degA = -1)
    {K₀ : Type} [CommRing K₀] [Algebra ℂ K₀] {G : ℤ → Submodule ℂ K₀}
    (P : LaurentCompletionPresentation ℂ 2 degA K₀ G) (m₀ : ℕ) (hm₀ : 0 < m₀) :
    let lc : ℤ → K₀ →ₗ[ℂ] ℂ := fun k => P.1.2.2 0 k
    (∀ (w k : ℤ) (y : K₀), y ∈ G w → w ≠ k * degA → lc k y = 0) ∧
    (∀ (w : ℤ) (y : K₀), y ∈ G w → ∃ k₀ : ℤ, ∀ k < k₀, lc k y = 0) ∧
    ∃ φ : K₀ →+* LaurentSeries ℂ,
      ∀ (y : K₀) (n : ℤ),
        (φ y).coeff n = if (m₀ : ℤ) ∣ n then lc (n / m₀) y else 0 := by
  intro lc
  have hdegA_neg : degA < 0 := by
    omega
  have hm₀_pos : (0 : ℤ) < (m₀ : ℤ) := Int.natCast_pos.mpr hm₀
  obtain ⟨hInt, h1_mem, _, hmul_mem, hcanon, hmul_law, hcoeff_eq, hcoeff_zero, -⟩ := P.2
  let pres := P.1
  have hzero : ∀ (w k : ℤ) (y : K₀), y ∈ G w → w ≠ k * degA → lc k y = 0 := by
    intro w k y hy hne
    let x := (pres.1 w).symm ⟨y, hy⟩
    have hx : (pres.1 w x : K₀) = y := congrArg Subtype.val ((pres.1 w).apply_symm_apply ⟨y, hy⟩)
    rw [← hx]
    exact hcoeff_zero 0 k w x (by simpa only [Nat.cast_zero, zero_mul, zero_add] using hne)
  have hbdd : ∀ (w : ℤ) (y : K₀), y ∈ G w → ∃ k₀ : ℤ, ∀ k < k₀, lc k y = 0 := by
    intro w y hy
    refine ⟨-(w.natAbs : ℤ) - 1, fun k hk => hzero w k y hy ?_⟩
    rcases hdegA with rfl | rfl <;> omega
  -- Construct φ : K₀ →+* LaurentSeries ℂ
  have hfin_supp : ∀ y : K₀, {n : ℤ | (if (m₀ : ℤ) ∣ n then lc (n / m₀) y else 0) ≠ 0}.Finite := by
    intro y
    obtain ⟨d, rfl⟩ := hInt.2 y
    induction d using DirectSum.induction_on with
    | zero =>
      simp
    | of w x =>
      rw [DirectSum.coeAddMonoidHom_of]
      refine (Set.finite_singleton ((m₀ : ℤ) * (w / degA))).subset ?_
      intro n hn
      simp only [Set.mem_ofPred_eq, ne_eq, ite_eq_right_iff, Classical.not_imp] at hn
      obtain ⟨hdvd, hne⟩ := hn
      have hwk : w = (n / m₀) * degA := by
        by_contra hne'
        exact hne (hzero w (n / m₀) x.1 x.2 hne')
      have hdiv_eq : w / degA = n / m₀ := by
        rw [hwk, Int.mul_ediv_cancel _ (ne_of_lt hdegA_neg)]
      simp only [Set.mem_singleton_iff, hdiv_eq]
      exact (Int.mul_ediv_cancel' hdvd).symm
    | add a b ha hb =>
      rw [map_add]
      refine (ha.union hb).subset ?_
      intro n hn
      simp only [Set.mem_ofPred_eq, ne_eq, ite_eq_right_iff, Classical.not_imp, map_add] at hn
      obtain ⟨hdvd, hne⟩ := hn
      by_cases h1 : lc (n / m₀) (DirectSum.coeAddMonoidHom G a) = 0
      · right
        simp only [Set.mem_ofPred_eq, ne_eq, ite_eq_right_iff, Classical.not_imp]
        exact ⟨hdvd, fun h2 => hne (by rw [h1, h2, add_zero])⟩
      · left
        simp only [Set.mem_ofPred_eq, ne_eq, ite_eq_right_iff, Classical.not_imp]
        exact ⟨hdvd, h1⟩
  let φFun : K₀ → LaurentSeries ℂ := fun y =>
    { coeff := fun n => if (m₀ : ℤ) ∣ n then lc (n / m₀) y else 0
      isPWO_support' := (hfin_supp y).isPWO }
  have hφ_coeff : ∀ (y : K₀) (n : ℤ), (φFun y).coeff n =
      if (m₀ : ℤ) ∣ n then lc (n / m₀) y else 0 := fun _ _ => rfl
  have hφ_add : ∀ x y : K₀, φFun (x + y) = φFun x + φFun y := by
    intro x y
    ext n
    simp only [HahnSeries.coeff_add, hφ_coeff, map_add]
    split_ifs <;> simp
  have hφ_zero : φFun 0 = 0 := by
    ext n
    simp [hφ_coeff]
  have hφ_one : φFun 1 = 1 := by
    have h1_eq : pres.2.1 (1 : LaurentPolynomial (Polynomial ℂ)) = (1 : K₀) := map_one _
    have h1_mem_GL : (1 : LaurentPolynomial (Polynomial ℂ)) ∈
        ({f : LaurentPolynomial (Polynomial ℂ) |
          ∀ (k : ℤ) (j : ℕ), (f.coeff k).coeff j ≠ 0 → (j : ℤ) * 2 + k * degA = 0} :
          Set (LaurentPolynomial (Polynomial ℂ))) := by
      intro k j hne
      rw [LaurentPolynomial.coeff_one] at hne
      by_cases hk : k = 0
      · subst hk
        simp only [↓reduceIte] at hne
        by_cases hj : j = 0
        · subst hj; simp
        · simp [Polynomial.coeff_one, hj] at hne
      · simp only [hk, ↓reduceIte, Polynomial.coeff_zero, ne_eq, not_true_eq_false] at hne
    have hlc1_0 : lc 0 (1 : K₀) = 1 := by
      rw [← h1_eq]
      have h0eq : (0 : ℤ) = (0 : ℕ) * 2 + (0 : ℤ) * degA := by simp
      have hc := hcanon 0 ⟨1, h1_mem_GL⟩
      rw [hc]
      have h1_mem' : (1 : LaurentPolynomial (Polynomial ℂ)) ∈
          ({f : LaurentPolynomial (Polynomial ℂ) |
            ∀ (k : ℤ) (j : ℕ), (f.coeff k).coeff j ≠ 0 →
              (j : ℤ) * 2 + k * degA = (0 : ℕ) * 2 + (0 : ℤ) * degA} :
            Set (LaurentPolynomial (Polynomial ℂ))) := by
        intro k j hne
        exact (h1_mem_GL k j hne).trans h0eq
      have heq := hcoeff_eq 0 0
        (TauCeti.ModuleTower.toLimQuotients _ _ ⟨1, h1_mem'⟩) ⟨1, h1_mem'⟩
        (by
          rw [← TauCeti.ModuleTower.limπ_apply]
          exact LinearMap.congr_fun (TauCeti.ModuleTower.limπ_comp_toLimQuotients _ _ _) _)
      have hcast :
          (pres.1 0 (TauCeti.ModuleTower.toLimQuotients _ _ ⟨1, h1_mem_GL⟩) : K₀) =
          (pres.1 ((0 : ℕ) * 2 + (0 : ℤ) * degA)
            (TauCeti.ModuleTower.toLimQuotients _ _ ⟨1, h1_mem'⟩) : K₀) := by
        rw [← hc, ← hcanon ((0 : ℕ) * 2 + (0 : ℤ) * degA) ⟨1, h1_mem'⟩]
      rw [hcast, heq, LaurentPolynomial.coeff_one]
      simp
    ext n
    rw [hφ_coeff, HahnSeries.coeff_one]
    by_cases hn : n = 0
    · subst hn
      simp [hlc1_0]
    · rw [ite_eq_right hn]
      by_cases hdvd : (m₀ : ℤ) ∣ n
      · rw [ite_eq_left hdvd]
        refine hzero 0 (n / m₀) 1 h1_mem ?_
        have hq : n / m₀ ≠ 0 := by
          intro h0
          have := Int.mul_ediv_cancel' hdvd
          rw [h0, mul_zero] at this
          exact hn this.symm
        rcases hdegA with rfl | rfl <;> omega
      · rw [ite_eq_right hdvd]
  -- Helper for hcoeff_eq with an arbitrary degree equality
  have hlc_of_rep : ∀ (k' : ℤ) (w : ℤ) (_hw : ((0 : ℕ) : ℤ) * 2 + k' * degA = w)
      (y : G w) (f : LaurentPolynomial (Polynomial ℂ))
      (hf : ∀ (k₁ : ℤ) (j : ℕ), (f.coeff k₁).coeff j ≠ 0 → (j : ℤ) * 2 + k₁ * degA = w),
      ((pres.1 w).symm y).1 (k'.toNat + 1) =
        TauCeti.ModuleTower.quotientsπ _ _ (k'.toNat + 1) ⟨f, hf⟩ →
      lc k' y.1 = (f.coeff k').coeff 0 := by
    rintro k' _ rfl y f hf hrep
    have hy : (pres.1 _ ((pres.1 _).symm y) : K₀) = y.1 :=
      congrArg Subtype.val ((pres.1 _).apply_symm_apply y)
    rw [← hy]
    exact hcoeff_eq 0 k' ((pres.1 _).symm y) ⟨f, hf⟩ hrep
  -- Multiplicativity on homogeneous elements
  have hlc_mul_homog : ∀ (u v : ℤ) (x : G u) (y : G v) (k : ℤ),
      k * degA = u + v →
      lc k ((x : K₀) * (y : K₀)) =
        if (degA ∣ u) ∧ (degA ∣ v) then lc (u / degA) x.1 * lc (v / degA) y.1 else 0 := by
    intro u v x y k hk
    let cx := (pres.1 u).symm x
    let cy := (pres.1 v).symm y
    have hx_eq : (pres.1 u cx : K₀) = x.1 := congrArg Subtype.val ((pres.1 u).apply_symm_apply x)
    have hy_eq : (pres.1 v cy : K₀) = y.1 := congrArg Subtype.val ((pres.1 v).apply_symm_apply y)
    let m₁ : ℕ := u.natAbs
    let m₂ : ℕ := v.natAbs
    let n : ℕ := max (max (u / degA).toNat (v / degA).toNat) k.toNat + 1
    -- Lift representatives at levels n + m₂ and n + m₁
    obtain ⟨a, ha⟩ := TauCeti.ModuleTower.quotientsπ_surjective _ _ (n + m₂) (cx.1 (n + m₂))
    obtain ⟨b, hb⟩ := TauCeti.ModuleTower.quotientsπ_surjective _ _ (n + m₁) (cy.1 (n + m₁))
    have ha_low : ∀ k' : ℤ, k' < -(m₁ : ℤ) → a.1.coeff k' = 0 := by
      intro k' hk'
      ext j
      rw [Polynomial.coeff_zero]
      by_contra hne
      have hdeg := a.2 k' j hne
      dsimp [m₁] at *
      rcases hdegA with rfl | rfl <;> omega
    have hb_low : ∀ k' : ℤ, k' < -(m₂ : ℤ) → b.1.coeff k' = 0 := by
      intro k' hk'
      ext j
      rw [Polynomial.coeff_zero]
      by_contra hne
      have hdeg := b.2 k' j hne
      dsimp [m₂] at *
      rcases hdegA with rfl | rfl <;> omega
    have hab : (a.1 : LaurentPolynomial (Polynomial ℂ)) * b.1 ∈
        ({f : LaurentPolynomial (Polynomial ℂ) |
          ∀ (k' : ℤ) (j : ℕ), (f.coeff k').coeff j ≠ 0 → (j : ℤ) * 2 + k' * degA = u + v} :
          Set (LaurentPolynomial (Polynomial ℂ))) := by
      intro k' j hne
      rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum] at hne
      change (Polynomial.lcoeff ℂ j) _ ≠ 0 at hne
      rw [map_sum] at hne
      obtain ⟨k1, _, hk1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [Finsupp.sum, map_sum] at hk1
      obtain ⟨k2, _, hk2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk1
      change (if k1 + k2 = k' then a.1.coeff k1 * b.1.coeff k2 else 0).coeff j ≠ 0 at hk2
      by_cases h12 : k1 + k2 = k'
      · rw [ite_eq_left h12, Polynomial.coeff_mul] at hk2
        obtain ⟨p, hp, hp_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk2
        have hp1 : (a.1.coeff k1).coeff p.1 ≠ 0 := left_ne_zero_of_mul hp_ne
        have hp2 : (b.1.coeff k2).coeff p.2 ≠ 0 := right_ne_zero_of_mul hp_ne
        have h1 := a.2 k1 p.1 hp1
        have h2 := b.2 k2 p.2 hp2
        have hp_sum : p.1 + p.2 = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rw [← h12, ← hp_sum]
        push_cast
        linarith
      · rw [ite_eq_right h12, Polynomial.coeff_zero] at hk2
        exact absurd rfl hk2
    have hxy_mem : (x : K₀) * (y : K₀) ∈ G (u + v) := hmul_mem u v x y
    have hxy_mem' : (pres.1 u cx : K₀) * (pres.1 v cy : K₀) ∈ G (u + v) := by
      simpa [hx_eq, hy_eq] using hxy_mem
    have hcx_le : ∀ m' : ℕ, m' ≤ n + m₂ →
        cx.1 m' = TauCeti.ModuleTower.quotientsπ _ _ m' a := fun m' hm' => by
      rw [← TauCeti.ModuleTower.limπ_apply]
      exact (TauCeti.ModuleTower.quotientsπ_eq_limπ_of_le (x := cx) hm'
        (by rw [TauCeti.ModuleTower.limπ_apply]; exact ha)).symm
    have hcy_le : ∀ m' : ℕ, m' ≤ n + m₁ →
        cy.1 m' = TauCeti.ModuleTower.quotientsπ _ _ m' b := fun m' hm' => by
      rw [← TauCeti.ModuleTower.limπ_apply]
      exact (TauCeti.ModuleTower.quotientsπ_eq_limπ_of_le (x := cy) hm'
        (by rw [TauCeti.ModuleTower.limπ_apply]; exact hb)).symm
    have hmul_step := hmul_law u v cx cy (k.toNat + 1) m₁ m₂ a b hab hxy_mem' ha_low hb_low
      (hcx_le _ (by omega))
      (hcy_le _ (by omega))
    have hlc_xy : lc k ((x : K₀) * (y : K₀)) = ((a.1 * b.1).coeff k).coeff 0 := by
      have hsub_eq : (⟨(pres.1 u cx : K₀) * (pres.1 v cy : K₀), hxy_mem'⟩ : G (u + v)) =
          ⟨(x : K₀) * (y : K₀), hxy_mem⟩ :=
        Subtype.ext (congrArg₂ (· * ·) hx_eq hy_eq)
      exact hlc_of_rep k (u + v) (by simp [hk])
        ⟨(x : K₀) * (y : K₀), hxy_mem⟩ (a.1 * b.1) hab (hsub_eq ▸ hmul_step)
    rw [hlc_xy]
    let aF : ℤ →₀ Polynomial ℂ := a.1.coeff
    let bF : ℤ →₀ Polynomial ℂ := b.1.coeff
    -- Expand ((a.1 * b.1).coeff k).coeff 0
    have hexpand : ((a.1 * b.1).coeff k).coeff 0 =
        ∑ k1 ∈ aF.support, ∑ k2 ∈ bF.support,
          if k1 + k2 = k then (a.1.coeff k1).coeff 0 * (b.1.coeff k2).coeff 0 else 0 := by
      rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
      change (Polynomial.lcoeff ℂ 0) _ = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k1 _
      rw [Finsupp.sum, map_sum]
      apply Finset.sum_congr rfl
      intro k2 _
      change (if k1 + k2 = k then a.1.coeff k1 * b.1.coeff k2 else 0).coeff 0 = _
      by_cases h12 : k1 + k2 = k
      · rw [ite_eq_left h12, ite_eq_left h12]
        exact Polynomial.mul_coeff_zero _ _
      · rw [ite_eq_right h12, ite_eq_right h12, Polynomial.coeff_zero]
    rw [hexpand]
    by_cases hdvd : (degA ∣ u) ∧ (degA ∣ v)
    · rw [ite_eq_left hdvd]
      obtain ⟨hdu, hdv⟩ := hdvd
      have hku : (u / degA) * degA = u := Int.ediv_mul_cancel hdu
      have hkv : (v / degA) * degA = v := Int.ediv_mul_cancel hdv
      have hk_sum : u / degA + v / degA = k := by
        have hmul_eq : (u / degA + v / degA) * degA = k * degA := by
          rw [add_mul, hku, hkv, hk]
        exact mul_right_cancel₀ (ne_of_lt hdegA_neg) hmul_eq
      have hlc_x : lc (u / degA) x.1 = (a.1.coeff (u / degA)).coeff 0 :=
        hlc_of_rep (u / degA) u (by simp [hku]) x a.1 a.2 (hcx_le ((u / degA).toNat + 1) (by omega))
      have hlc_y : lc (v / degA) y.1 = (b.1.coeff (v / degA)).coeff 0 :=
        hlc_of_rep (v / degA) v (by simp [hkv]) y b.1 b.2 (hcy_le ((v / degA).toNat + 1) (by omega))
      rw [hlc_x, hlc_y]
      have ha_only : ∀ k1, k1 ≠ u / degA → (a.1.coeff k1).coeff 0 = 0 := by
        intro k1 hne
        by_contra h0
        have hdeg := a.2 k1 0 h0
        simp only [Nat.cast_zero, zero_mul, zero_add] at hdeg
        exact hne (mul_right_cancel₀ (ne_of_lt hdegA_neg) (hdeg.trans hku.symm))
      have hb_only : ∀ k2, k2 ≠ v / degA → (b.1.coeff k2).coeff 0 = 0 := by
        intro k2 hne
        by_contra h0
        have hdeg := b.2 k2 0 h0
        simp only [Nat.cast_zero, zero_mul, zero_add] at hdeg
        exact hne (mul_right_cancel₀ (ne_of_lt hdegA_neg) (hdeg.trans hkv.symm))
      by_cases h1 : u / degA ∈ aF.support
      · by_cases h2 : v / degA ∈ bF.support
        · rw [Finset.sum_eq_single (u / degA)]
          · rw [Finset.sum_eq_single (v / degA)]
            · rw [ite_eq_left hk_sum]
            · intro k2 _ hne2
              by_cases h12 : u / degA + k2 = k
              · rw [ite_eq_left h12, hb_only k2 hne2, mul_zero]
              · rw [ite_eq_right h12]
            · intro hnot; exact absurd h2 hnot
          · intro k1 _ hne1
            apply Finset.sum_eq_zero
            intro k2 _
            by_cases h12 : k1 + k2 = k
            · rw [ite_eq_left h12, ha_only k1 hne1, zero_mul]
            · rw [ite_eq_right h12]
          · intro hnot; exact absurd h1 hnot
        · have hb0 : (b.1.coeff (v / degA)).coeff 0 = 0 := by
            have := Finsupp.notMem_support_iff.mp h2
            change (b.1.coeff (v / degA)).coeff 0 = 0
            rw [this, Polynomial.coeff_zero]
          rw [hb0, mul_zero]
          apply Finset.sum_eq_zero
          intro k1 _
          apply Finset.sum_eq_zero
          intro k2 hk2
          have hne2 : k2 ≠ v / degA := fun heq => h2 (heq ▸ hk2)
          by_cases h12 : k1 + k2 = k
          · rw [ite_eq_left h12, hb_only k2 hne2, mul_zero]
          · rw [ite_eq_right h12]
      · have ha0 : (a.1.coeff (u / degA)).coeff 0 = 0 := by
          have := Finsupp.notMem_support_iff.mp h1
          change (a.1.coeff (u / degA)).coeff 0 = 0
          rw [this, Polynomial.coeff_zero]
        rw [ha0, zero_mul]
        apply Finset.sum_eq_zero
        intro k1 hk1
        have hne1 : k1 ≠ u / degA := fun heq => h1 (heq ▸ hk1)
        apply Finset.sum_eq_zero
        intro k2 _
        by_cases h12 : k1 + k2 = k
        · rw [ite_eq_left h12, ha_only k1 hne1, zero_mul]
        · rw [ite_eq_right h12]
    · rw [ite_eq_right hdvd]
      apply Finset.sum_eq_zero
      intro k1 _
      apply Finset.sum_eq_zero
      intro k2 _
      by_cases h12 : k1 + k2 = k
      · rw [ite_eq_left h12]
        rcases not_and_or.mp hdvd with hnu | hnv
        · have ha0 : (a.1.coeff k1).coeff 0 = 0 := by
            by_contra h0
            have hdeg := a.2 k1 0 h0
            simp only [Nat.cast_zero, zero_mul, zero_add] at hdeg
            exact hnu ⟨k1, by linarith⟩
          rw [ha0, zero_mul]
        · have hb0 : (b.1.coeff k2).coeff 0 = 0 := by
            by_contra h0
            have hdeg := b.2 k2 0 h0
            simp only [Nat.cast_zero, zero_mul, zero_add] at hdeg
            exact hnv ⟨k2, by linarith⟩
          rw [hb0, mul_zero]
      · rw [ite_eq_right h12]
  have hφ_homog : ∀ (u : ℤ) (x : G u),
      φFun x.1 = if degA ∣ u then HahnSeries.single ((m₀ : ℤ) * (u / degA)) (lc (u / degA) x.1) else 0 := by
    intro u x
    ext n
    rw [hφ_coeff]
    by_cases hdu : degA ∣ u
    · rw [ite_eq_left hdu, HahnSeries.coeff_single]
      by_cases hn : n = (m₀ : ℤ) * (u / degA)
      · subst hn
        have hdvd : (m₀ : ℤ) ∣ (m₀ : ℤ) * (u / degA) := dvd_mul_right _ _
        rw [ite_eq_left hdvd, ite_eq_left rfl, Int.mul_ediv_cancel_left _ (ne_of_gt hm₀_pos)]
      · rw [ite_eq_right hn]
        by_cases hdvd : (m₀ : ℤ) ∣ n
        · rw [ite_eq_left hdvd]
          refine hzero u (n / m₀) x.1 x.2 ?_
          intro hEq
          have hdiv_eq : u / degA = n / m₀ := by
            rw [hEq, Int.mul_ediv_cancel _ (ne_of_lt hdegA_neg)]
          exact hn (by rw [hdiv_eq, Int.mul_ediv_cancel' hdvd])
        · rw [ite_eq_right hdvd]
    · rw [ite_eq_right hdu, HahnSeries.coeff_zero]
      by_cases hdvd : (m₀ : ℤ) ∣ n
      · rw [ite_eq_left hdvd]
        exact hzero u (n / m₀) x.1 x.2 (fun hEq => hdu ⟨n / m₀, by linarith⟩)
      · rw [ite_eq_right hdvd]
  have hφ_mul_homog : ∀ (u v : ℤ) (x : G u) (y : G v),
      φFun ((x : K₀) * (y : K₀)) = φFun x.1 * φFun y.1 := by
    intro u v x y
    rw [hφ_homog (u + v) ⟨(x : K₀) * (y : K₀), hmul_mem u v x y⟩,
      hφ_homog u x, hφ_homog v y]
    by_cases hdu : degA ∣ u
    · by_cases hdv : degA ∣ v
      · have hduv : degA ∣ u + v := dvd_add hdu hdv
        rw [ite_eq_left hduv, ite_eq_left hdu, ite_eq_left hdv, HahnSeries.single_mul_single]
        have hkuv : (u + v) / degA = u / degA + v / degA := by
          have h1 := Int.ediv_mul_cancel hdu
          have h2 := Int.ediv_mul_cancel hdv
          have h3 := Int.ediv_mul_cancel hduv
          exact mul_right_cancel₀ (ne_of_lt hdegA_neg) (by linarith)
        rw [hlc_mul_homog u v x y ((u + v) / degA) (Int.ediv_mul_cancel hduv),
          ite_eq_left ⟨hdu, hdv⟩, hkuv, mul_add]
      · rw [ite_eq_left hdu, ite_eq_right hdv, mul_zero]
        by_cases hduv : degA ∣ u + v
        · rw [ite_eq_left hduv, hlc_mul_homog u v x y ((u + v) / degA) (Int.ediv_mul_cancel hduv),
            ite_eq_right (fun h => hdv h.2), map_zero]
        · rw [ite_eq_right hduv]
    · rw [ite_eq_right hdu, zero_mul]
      by_cases hduv : degA ∣ u + v
      · rw [ite_eq_left hduv, hlc_mul_homog u v x y ((u + v) / degA) (Int.ediv_mul_cancel hduv),
          ite_eq_right (fun h => hdu h.1), map_zero]
      · rw [ite_eq_right hduv]
  have hφ_mul : ∀ x y : K₀, φFun (x * y) = φFun x * φFun y := by
    intro x y
    obtain ⟨dx, rfl⟩ := hInt.2 x
    obtain ⟨dy, rfl⟩ := hInt.2 y
    induction dx using DirectSum.induction_on with
    | zero => simp [hφ_zero]
    | of u gx =>
      rw [DirectSum.coeAddMonoidHom_of]
      induction dy using DirectSum.induction_on with
      | zero => simp [hφ_zero]
      | of v gy =>
        rw [DirectSum.coeAddMonoidHom_of]
        exact hφ_mul_homog u v gx gy
      | add b₁ b₂ hb₁ hb₂ =>
        rw [map_add, mul_add, hφ_add, hφ_add, mul_add, hb₁, hb₂]
    | add a₁ a₂ ha₁ ha₂ =>
      rw [map_add, add_mul, hφ_add, hφ_add, add_mul, ha₁, ha₂]
  refine ⟨hzero, hbdd, {
    toFun := φFun
    map_one' := hφ_one
    map_mul' := hφ_mul
    map_zero' := hφ_zero
    map_add' := hφ_add }, hφ_coeff⟩

/-- On the graded Laurent completion `L = ℂ[z]((a))` (`blowupLaurent ℂ r`), setting `z ↦ 0`
and `a ↦ T^{m₀}` (`m₀ > 0`) yields: (i) degree vanishing of the `z^0 a^k` coefficients `lc_k`,
(ii) lower-boundedness of `lc_k` on each homogeneous piece, and (iii) a ring homomorphism
`φ : L →+* LaurentSeries ℂ` with `(φ y).coeff n = lc_{n / m₀} y` when `m₀ ∣ n` and `0` otherwise. -/
@[blueprint "ROOT.nonempty.general_nonrational.base_map_injective.laurent_z_zero_eval"]
theorem laurentZZeroEval (r : ℤ) (m₀ : ℕ) (hm₀ : 0 < m₀) :
    let degA : ℤ := if Even r then -2 else -1
    let lc : ℤ → (blowupLaurent ℂ r).1 →ₗ[ℂ] ℂ := fun k => (blowupLaurent ℂ r).2.2.2.2.1.2.2 0 k
    (∀ (w k : ℤ) (y : (blowupLaurent ℂ r).1),
      y ∈ (blowupLaurent ℂ r).2.2.2.1 w → w ≠ k * degA → lc k y = 0) ∧
    (∀ (w : ℤ) (y : (blowupLaurent ℂ r).1),
      y ∈ (blowupLaurent ℂ r).2.2.2.1 w → ∃ k₀ : ℤ, ∀ k < k₀, lc k y = 0) ∧
    ∃ φ : (blowupLaurent ℂ r).1 →+* LaurentSeries ℂ,
      ∀ (y : (blowupLaurent ℂ r).1) (n : ℤ),
        (φ y).coeff n = if (m₀ : ℤ) ∣ n then lc (n / m₀) y else 0 :=
  laurentPresentation_zZeroEval (by split_ifs <;> simp) (blowupLaurent ℂ r).2.2.2.2 m₀ hm₀

end HodgeAtoms
