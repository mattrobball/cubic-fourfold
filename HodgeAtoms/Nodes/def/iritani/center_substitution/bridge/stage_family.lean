module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_monomial
public import HodgeAtoms.Nodes.«def».iritani.center_substitution.substitution_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.super_monomials
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.stage_family.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.filtration_power
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul.api
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public section

open scoped Classical TensorProduct

namespace HodgeAtoms

open QRR

/-- Multiplying the series of a Novikov shift by the series of a product of single variables in
increasing order gives the series of the shifted monomial. -/
theorem familySeries_delta_mul_vars_eq {J Lam : Type} [AddCommGroup Lam] [LinearOrder J]
    (θ : J → ℤ) (Eff : AddSubmonoid Lam)
    (hEff : ∀ x ∈ effMonomialCone (BW := J) Eff,
      {fs : List (Lam × (J →₀ ℕ)) |
        (∀ y ∈ fs, y ∈ effMonomialCone (BW := J) Eff ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    {l : Lam} (hl : l ∈ Eff) (w : List J) (hw : w.Pairwise (· ≤ ·)) :
    familySeries θ (effMonomialCone (BW := J) Eff) hEff
        (fun s => if s = (l, 0) then 1 else 0) *
      (w.map (fun j => familySeries θ (effMonomialCone (BW := J) Eff) hEff
        (fun s => if s = (0, Finsupp.single j 1) then 1 else 0))).prod =
    familySeries θ (effMonomialCone (BW := J) Eff) hEff
      (fun s => if s = (l, Multiset.toFinsupp (w : Multiset J)) then 1 else 0) := by
  classical
  let x : J → TwistSeries (familyTwist θ (effMonomialCone (BW := J) Eff) hEff) :=
    fun j => familySeries θ (effMonomialCone (BW := J) Eff) hEff
      (fun s => if s = (0, Finsupp.single j 1) then 1 else 0)
  change familySeries θ (effMonomialCone (BW := J) Eff) hEff
      (fun s => if s = (l, 0) then 1 else 0) * (w.map x).prod =
    familySeries θ (effMonomialCone (BW := J) Eff) hEff
      (fun s => if s = (l, Multiset.toFinsupp (w : Multiset J)) then 1 else 0)
  revert hw
  induction w using List.reverseRecOn with
  | nil =>
      intro hw
      simp
  | append_singleton w' j ih =>
      intro hw
      rw [List.pairwise_append] at hw
      obtain ⟨hw', -, hall⟩ := hw
      have hall' : ∀ a ∈ w', a ≤ j := fun a ha => hall a ha j (by simp)
      rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
        ← mul_assoc, ih hw']
      set m' : J →₀ ℕ := Multiset.toFinsupp (w' : Multiset J) with hm'
      have htof : Multiset.toFinsupp ((w' ++ [j] : List J) : Multiset J) =
          m' + Finsupp.single j 1 := by
        have h1 : ((w' ++ [j] : List J) : Multiset J) = (w' : Multiset J) + {j} := by
          rw [← Multiset.coe_add w' [j], Multiset.coe_singleton]
        rw [h1, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]
      rw [htof]
      let F0 : Lam × (J →₀ ℕ) → ℂ := fun s => if s = (l, m') then 1 else 0
      let G0 : Lam × (J →₀ ℕ) → ℂ := fun s => if s = (0, Finsupp.single j 1) then 1 else 0
      change familySeries θ (effMonomialCone (BW := J) Eff) hEff F0 *
          familySeries θ (effMonomialCone (BW := J) Eff) hEff G0 =
        familySeries θ (effMonomialCone (BW := J) Eff) hEff
          (fun s => if s = (l, m' + Finsupp.single j 1) then 1 else 0)
      have hF0 : ∀ s, s ∉ effMonomialCone (BW := J) Eff → F0 s = 0 := by
        intro s hs
        dsimp only [F0]
        by_cases h : s = (l, m')
        · rw [ite_eq_left h]; exact absurd (h ▸ (mem_effMonomialCone.mpr hl)) hs
        · rw [ite_eq_right h]
      have hG0 : ∀ s, s ∉ effMonomialCone (BW := J) Eff → G0 s = 0 := by
        intro s hs
        dsimp only [G0]
        by_cases h : s = (0, Finsupp.single j 1)
        · rw [ite_eq_left h]; exact absurd (h ▸ (mem_effMonomialCone.mpr (Eff.zero_mem))) hs
        · rw [ite_eq_right h]
      rw [familySeries_mul θ (effMonomialCone (BW := J) Eff) hEff F0 G0 hF0 hG0]
      have hbulk : bulkFamilyProd θ F0 G0 =
          fun s => if s = (l, m' + Finsupp.single j 1) then
            (bulkProdSign θ (l, m') ((0 : Lam), Finsupp.single j 1) : ℂ) else 0 := by
        funext s
        rw [bulkFamilyProd_def]
        rw [finsum_eq_sum_of_support_subset
          (f := fun p : (Lam × (J →₀ ℕ)) × (Lam × (J →₀ ℕ)) =>
            if p.1 + p.2 = s then (bulkProdSign θ p.1 p.2 : ℂ) * F0 p.1 * G0 p.2 else 0)
          (s := {(((l, m') : Lam × (J →₀ ℕ)), ((0 : Lam), Finsupp.single j 1))}) ?_]
        · rw [Finset.sum_singleton]
          by_cases hsum : (l, m') + ((0 : Lam), Finsupp.single j 1) = s
          · have hs : s = (l, m' + Finsupp.single j 1) := by
              rw [← hsum]; ext <;> simp
            rw [ite_eq_left hsum, ite_eq_left hs]
            simp [F0, G0]
          · have hs : s ≠ (l, m' + Finsupp.single j 1) := by
              intro h; apply hsum; rw [h]; ext <;> simp
            rw [ite_eq_right hsum, ite_eq_right hs]
        · intro z hz
          rw [Finset.mem_coe, Finset.mem_singleton]
          by_contra hne
          apply hz
          by_cases h1 : z.1 = (l, m')
          · have h2 : z.2 ≠ ((0 : Lam), Finsupp.single j 1) := by
              intro h2; exact hne (Prod.ext h1 h2)
            simp [F0, G0, h1, h2]
          · simp [F0, h1]
      have hsign : bulkProdSign θ (l, m') ((0 : Lam), Finsupp.single j 1) = 1 := by
        rw [bulkProdSign_eq]
        have hzero : bulkCrossExp θ m' (Finsupp.single j 1) = 0 := by
          rw [bulkCrossExp_single_right]
          by_cases hodd : Odd (θ j)
          · rw [ite_eq_left hodd]
            rw [bulkAfterExp_def]
            rw [Finsupp.sum]
            refine Finset.sum_eq_zero fun k hk => ?_
            have hkmem : k ∈ w' := by
              have hk' : m' k ≠ 0 := Finsupp.mem_support_iff.mp hk
              rw [hm'] at hk'
              have hcount : (w' : Multiset J).count k ≠ 0 := by
                simpa [Multiset.toFinsupp_apply] using hk'
              exact Multiset.mem_coe.mp (Multiset.count_pos.mp (Nat.pos_of_ne_zero hcount))
            have hle : k ≤ j := hall' k hkmem
            have hlt : ¬ j < k := not_lt.mpr hle
            simp [hlt]
          · rw [ite_eq_right hodd]
        rw [hzero, pow_zero]
      have hfun : bulkFamilyProd θ F0 G0 =
          fun s => if s = (l, m' + Finsupp.single j 1) then (1 : ℂ) else 0 := by
        rw [hbulk]
        funext s
        rw [hsign]
        simp
      rw [hfun]

/-- Multiplying the series of a Novikov shift by the super monomial of the single variables of
`m` gives the series of the shifted monomial `m`. -/
theorem familySeries_delta_mul_superMonomial_eq {J Lam : Type} [AddCommGroup Lam] [LinearOrder J]
    (θ : J → ℤ) (Eff : AddSubmonoid Lam)
    (hEff : ∀ x ∈ effMonomialCone (BW := J) Eff,
      {fs : List (Lam × (J →₀ ℕ)) |
        (∀ y ∈ fs, y ∈ effMonomialCone (BW := J) Eff ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    {l : Lam} (hl : l ∈ Eff) (m : J →₀ ℕ) :
    familySeries θ (effMonomialCone (BW := J) Eff) hEff
        (fun s => if s = (l, 0) then 1 else 0) *
      ((m.toMultiset.sort (· ≤ ·)).map (fun j =>
        familySeries θ (effMonomialCone (BW := J) Eff) hEff
          (fun s => if s = (0, Finsupp.single j 1) then 1 else 0))).prod =
    familySeries θ (effMonomialCone (BW := J) Eff) hEff
      (fun s => if s = (l, m) then 1 else 0) := by
  classical
  rw [familySeries_delta_mul_vars_eq θ Eff hEff hl (m.toMultiset.sort (· ≤ ·))
    (Multiset.pairwise_sort _ _)]
  congr 1
  funext s
  have htof : Multiset.toFinsupp ((m.toMultiset.sort (· ≤ ·) : List J) : Multiset J) = m := by
    rw [Multiset.sort_eq, Finsupp.toMultiset_toFinsupp]
  rw [htof]

/-- A stage monomial vanishes unless its energy is below the cutoff, its bulk degree is at most
`n`, all its positions are at most `n`, and no odd variable is repeated. -/
theorem eulerStageMonomial_eq_zero_of_not {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J]
    (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ) (n : ℕ) (d : Γ) (m : J →₀ ℕ)
    (h : ¬ (ω d < ((n + 1 : ℕ) : ℝ) ∧ m.degree ≤ n ∧
      ∀ j, m j ≠ 0 → pos j ≤ n ∧ ¬ (Odd (degx j) ∧ 1 < m j))) :
    eulerStageMonomial ω degx pos n d m = 0 := by
  classical
  rw [eulerStageMonomial_def, Ideal.Quotient.eq_zero_iff_mem]
  let I := novikovFiltration ω degx pos n
  let w := m.toMultiset.sort (· ≤ ·)
  change eulerPolyMonomial Γ degx 0 d * (w.map (eulerPolyVar Γ degx)).prod ∈ I
  have hwmem : ∀ j ∈ w, m j ≠ 0 := by
    intro j hj
    have hj' : j ∈ (w : Multiset J) := Multiset.mem_coe.mpr hj
    have hsort : ((m.toMultiset.sort (· ≤ ·) : List J) : Multiset J) = m.toMultiset :=
      Multiset.sort_eq (s := m.toMultiset) (r := (· ≤ ·))
    change j ∈ ((m.toMultiset.sort (· ≤ ·) : List J) : Multiset J) at hj'
    rw [hsort] at hj'
    exact Finsupp.mem_support_iff.mp ((Finsupp.mem_toMultiset m j).mp hj')
  have hmemw : ∀ {j : J}, m j ≠ 0 → j ∈ w := by
    intro j hj
    have h1 : j ∈ m.support := Finsupp.mem_support_iff.mpr hj
    have h2 : j ∈ m.toMultiset := (Finsupp.mem_toMultiset m j).mpr h1
    have h3 : j ∈ ((w : List J) : Multiset J) := by
      rw [show ((w : List J) : Multiset J) = m.toMultiset by
        dsimp [w]
        exact Multiset.sort_eq (s := m.toMultiset) (r := (· ≤ ·))]
      exact h2
    exact Multiset.mem_coe.mp h3
  have hlen : w.length = m.degree := by
    dsimp [w]
    rw [Multiset.length_sort, Finsupp.card_toMultiset]
    rw [Finsupp.degree_apply]
    rfl
  have hlist_mem : ∀ (l : List J) {j : J}, j ∈ l →
      eulerPolyVar Γ degx j ∈ I → (l.map (eulerPolyVar Γ degx)).prod ∈ I := by
    intro l
    induction l with
    | nil => intro j hj; simp at hj
    | cons a l ih =>
        intro j hj hjI
        rw [List.map_cons, List.prod_cons]
        rcases List.mem_cons.mp hj with rfl | hjl
        · exact Ideal.mul_mem_right _ I hjI
        · exact Ideal.mul_mem_left I (eulerPolyVar Γ degx a) (ih hjl hjI)
  by_cases hbad : ∃ j, m j ≠ 0 ∧ (n + 1 ≤ pos j ∨ (Odd (degx j) ∧ 1 < m j))
  · obtain ⟨j, hmj, hcase⟩ := hbad
    by_cases hposj : n + 1 ≤ pos j
    · have hvar : eulerPolyVar Γ degx j ∈ I :=
        eulerPolyVar_mem_novikovFiltration_of_le ω degx pos n hposj
      have hpr : (w.map (eulerPolyVar Γ degx)).prod ∈ I := hlist_mem w (hmemw hmj) hvar
      exact Ideal.mul_mem_left I (eulerPolyMonomial Γ degx 0 d) hpr
    · have hoddrep : Odd (degx j) ∧ 1 < m j := by
        rcases hcase with hp | ho
        · exact absurd hp hposj
        · exact ho
      have hx : ∀ i k : J, eulerPolyVar Γ degx i * eulerPolyVar Γ degx k =
          superSwapSign degx i k •
            (eulerPolyVar Γ degx k * eulerPolyVar Γ degx i) :=
        fun i k => eulerPolyVar_mul_anticomm degx i k
      have hzero : (w.map (eulerPolyVar Γ degx)).prod = 0 := by
        change ((m.toMultiset.sort (· ≤ ·)).map (eulerPolyVar Γ degx)).prod = 0
        rw [← superMonomial_def]
        exact superMonomial_eq_zero degx (fun j => eulerPolyVar Γ degx j) hx m j
          hoddrep.1 hoddrep.2
      rw [hzero, mul_zero]
      exact I.zero_mem
  · have hpos_all : ∀ j ∈ w, pos j < n + 1 := by
      intro j hj
      have hmj := hwmem j hj
      by_contra hge
      exact hbad ⟨j, hmj, Or.inl (Nat.le_of_not_lt hge)⟩
    by_cases hωbig : ((n + 1 : ℕ) : ℝ) ≤ ω d
    · have hmon : eulerPolyMonomial Γ degx 0 d ∈ I :=
        eulerPolyMonomial_mem_novikovFiltration_of_le ω degx pos n hωbig
      exact Ideal.mul_mem_right _ I hmon
    · have hωlt : ω d < ((n + 1 : ℕ) : ℝ) := lt_of_not_ge hωbig
      by_cases hdeg : m.degree ≤ n
      · have hgood : ∀ j, m j ≠ 0 → pos j ≤ n ∧ ¬ (Odd (degx j) ∧ 1 < m j) := by
          intro j hmj
          constructor
          · by_contra hgt
            exact hbad ⟨j, hmj, Or.inl (Nat.succ_le_of_lt (Nat.lt_of_not_le hgt))⟩
          · intro ho
            exact hbad ⟨j, hmj, Or.inr ho⟩
        exact absurd ⟨hωlt, hdeg, hgood⟩ h
      · have hdeg_gt : n < m.degree := Nat.lt_of_not_le hdeg
        have hlen_ge : n + 1 ≤ w.length := by
          have := hlen
          omega
        have hpr : (w.map (eulerPolyVar Γ degx)).prod ∈ I :=
          eulerPolyVarProd_mem_novikovFiltration_of_le ω degx pos n hlen_ge hpos_all
        exact Ideal.mul_mem_left I (eulerPolyMonomial Γ degx 0 d) hpr

/-- The double series over curve classes and Laurent powers is a finite sum over a finite set of
exponents, outside which the stage monomial vanishes. -/
theorem stageFamily_finsum_eq_sum {Γ J H : Type} [AddCommMonoid Γ] [LinearOrder J]
    [Ring H] [Algebra ℂ H]
    (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
    (hω : ∀ n : ℕ, {d : Γ | ω d < (n : ℝ)}.Finite)
    (hpos : ∀ n : ℕ, {j : J | pos j ≤ n}.Finite)
    (n : ℕ) (g : Γ × (J →₀ ℕ) → ℤ → H)
    (hg : ∀ p, (Function.support (g p)).Finite) :
    ∃ P : Finset (Γ × (J →₀ ℕ)),
      (∀ p, p ∉ P → eulerStageMonomial ω degx pos n p.1 p.2 = 0) ∧
      (∑ᶠ (p : Γ × (J →₀ ℕ)) (a : ℤ),
        (eulerStageMonomial ω degx pos n p.1 p.2 *
          laurentToEulerStage ω degx pos n (LaurentPolynomial.T a)) ⊗ₜ[ℂ] g p a) =
      ∑ p ∈ P, ∑ a ∈ (hg p).toFinset,
        (eulerStageMonomial ω degx pos n p.1 p.2 *
          laurentToEulerStage ω degx pos n (LaurentPolynomial.T a)) ⊗ₜ[ℂ] g p a := by
  classical
  let Spos : Set J := {j | pos j ≤ n}
  haveI hSfin : Finite Spos := (hpos n).to_subtype
  letI : Fintype Spos := Fintype.ofFinite Spos
  let Mset : Set (J →₀ ℕ) := {m | m.degree ≤ n ∧ ∀ j, m j ≠ 0 → pos j ≤ n}
  have hMfin : Mset.Finite := by
    let f : {m : J →₀ ℕ // m ∈ Mset} → (Spos → Fin (n + 1)) := fun m j =>
      ⟨m.1 j.1, Nat.lt_succ_of_le (le_trans (Finsupp.le_degree j.1 m.1) m.2.1)⟩
    have hf : Function.Injective f := by
      intro m1 m2 h
      apply Subtype.ext
      apply Finsupp.ext
      intro j
      by_cases hj : pos j ≤ n
      · have h' : f m1 ⟨j, hj⟩ = f m2 ⟨j, hj⟩ := congrFun h ⟨j, hj⟩
        exact congrArg Fin.val h'
      · have h1 : m1.1 j = 0 := by
          by_contra hne
          exact hj (m1.2.2 j hne)
        have h2 : m2.1 j = 0 := by
          by_contra hne
          exact hj (m2.2.2 j hne)
        rw [h1, h2]
    haveI : Finite {m : J →₀ ℕ // m ∈ Mset} := Finite.of_injective f hf
    exact Set.finite_coe_iff.mp inferInstance
  let Pset : Set (Γ × (J →₀ ℕ)) :=
    {p | ω p.1 < ((n + 1 : ℕ) : ℝ) ∧ p.2.degree ≤ n ∧ ∀ j, p.2 j ≠ 0 → pos j ≤ n}
  have hPset : Pset.Finite := by
    have hD : {d : Γ | ω d < ((n + 1 : ℕ) : ℝ)}.Finite := hω (n + 1)
    refine (hD.prod hMfin).subset ?_
    rintro ⟨d, m⟩ ⟨hd, hmdeg, hmpos⟩
    exact ⟨hd, hmdeg, hmpos⟩
  let P : Finset (Γ × (J →₀ ℕ)) := hPset.toFinset
  refine ⟨P, ?_, ?_⟩
  · intro p hp
    have hp' : p ∉ Pset := by
      intro hmem
      exact hp ((Set.Finite.mem_toFinset hPset).mpr hmem)
    apply eulerStageMonomial_eq_zero_of_not
    intro hgood
    exact hp' ⟨hgood.1, hgood.2.1, fun j hj => (hgood.2.2 j hj).1⟩
  · let term : (Γ × (J →₀ ℕ)) → ℤ → (EulerStage ω degx pos n ⊗[ℂ] H) :=
      fun p a => (eulerStageMonomial ω degx pos n p.1 p.2 *
        laurentToEulerStage ω degx pos n (LaurentPolynomial.T a)) ⊗ₜ[ℂ] g p a
    change (∑ᶠ (p : Γ × (J →₀ ℕ)) (a : ℤ), term p a) =
      ∑ p ∈ P, ∑ a ∈ (hg p).toFinset, term p a
    have hinner : ∀ p, Function.support (fun a : ℤ => term p a) ⊆ (hg p).toFinset := by
      intro p a ha
      by_contra hmem
      have hmem' : a ∉ (hg p).toFinset := by simpa using hmem
      have hg0 : g p a = 0 := by
        by_contra hne
        exact hmem' ((Set.Finite.mem_toFinset (hg p)).mpr hne)
      apply ha
      simp [term, hg0]
    have houter : Function.support (fun p : Γ × (J →₀ ℕ) =>
        ∑ᶠ a : ℤ, term p a) ⊆ P := by
      intro p hp
      by_contra hmem
      have hp_not : p ∉ Pset := by
        intro hmem'
        exact hmem ((Set.Finite.mem_toFinset hPset).mpr hmem')
      have hzero : eulerStageMonomial ω degx pos n p.1 p.2 = 0 := by
        apply eulerStageMonomial_eq_zero_of_not
        intro hgood
        exact hp_not ⟨hgood.1, hgood.2.1, fun j hj => (hgood.2.2 j hj).1⟩
      have hinner0 : (∑ᶠ a : ℤ, term p a) = 0 := by
        rw [finsum_eq_sum_of_support_subset _ (hinner p)]
        refine Finset.sum_eq_zero fun a ha => ?_
        simp [term, hzero]
      exact hp hinner0
    rw [finsum_eq_sum_of_support_subset _ houter]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [finsum_eq_sum_of_support_subset _ (hinner p)]

/-- Reading a stage element with prescribed coefficients: after evaluation at the lattice classes
and truncation at one exponent, each coordinate is the truncation of the series of the prescribed
coefficients, summed over the curve classes with the same lattice class. -/
theorem stageTruncation_family_coeff {Γ J Lam H I : Type} [AddCommMonoid Γ] [LinearOrder J]
    [AddCommGroup Lam] [Ring H] [Algebra ℂ H] [Fintype I]
    (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ) (Eff : AddSubmonoid Lam)
    (hEff : ∀ x ∈ effMonomialCone (BW := J) Eff, {fs : List (Lam × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ effMonomialCone (BW := J) Eff ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (coord : Γ →+ Lam) (hcoord : ∀ d, coord d ∈ Eff) (hfib : ∀ l, {d | coord d = l}.Finite)
    (hω : ∀ n : ℕ, {d | ω d < n}.Finite) (hpos : ∀ n, {j | pos j ≤ n}.Finite)
    (s : Lam × (J →₀ ℕ)) {A : Type} [Ring A] [Algebra ℂ A]
    (π : TwistSeries (familyTwist degx (effMonomialCone Eff) hEff) →ₐ[ℂ] A)
    (hπ : ∀ f, π f = 0 ↔
      ∀ p ∈ (familyTwist degx (effMonomialCone Eff) hEff).anti s, f.coeff p.1 = 0)
    (n : ℕ) (Ξ : EulerStage ω degx pos n →ₐ[ℂ] LaurentPolynomial A)
    (hmon : ∀ (a : ℤ) (d : Γ),
      Ξ (Ideal.Quotient.mk (novikovFiltration ω degx pos n) (eulerPolyMonomial Γ degx a d)) =
        LaurentPolynomial.C (π (familySeries degx (effMonomialCone Eff) hEff
          fun s => if s = (coord d, 0) then 1 else 0)) * LaurentPolynomial.T a)
    (hvar : ∀ j : J,
      Ξ (Ideal.Quotient.mk (novikovFiltration ω degx pos n) (eulerPolyVar Γ degx j)) =
        LaurentPolynomial.C (π (familySeries degx (effMonomialCone Eff) hEff
          fun s => if s = (0, Finsupp.single j 1) then 1 else 0)))
    (φ : Module.Basis I ℂ H) (g : Γ × (J →₀ ℕ) → ℤ → H)
    (hg : ∀ p, (Function.support (g p)).Finite) (i : I) (c : ℤ) :
    (Ξ ((φ.baseChange (EulerStage ω degx pos n)).repr
      (∑ᶠ (p : Γ × (J →₀ ℕ)) (a : ℤ),
        (eulerStageMonomial ω degx pos n p.1 p.2 *
          laurentToEulerStage ω degx pos n (LaurentPolynomial.T a)) ⊗ₜ[ℂ] g p a) i)).coeff c =
      π (familySeries degx (effMonomialCone Eff) hEff fun s' =>
        ∑ d ∈ (hfib s'.1).toFinset, φ.repr (g (d, s'.2) c) i) := by
  classical
  obtain ⟨P, hPzero, hXsum⟩ := stageFamily_finsum_eq_sum
    ω degx pos hω hpos n g hg
  have hT_eval : ∀ a : ℤ,
      Ξ (laurentToEulerStage ω degx pos n (LaurentPolynomial.T a)) =
        LaurentPolynomial.T a := by
    intro a
    have h1 : laurentToEulerStage ω degx pos n (LaurentPolynomial.T a) =
        Ideal.Quotient.mk (novikovFiltration ω degx pos n)
          (eulerPolyMonomial Γ degx a 0) := by
      rw [laurentToEulerStage_def, AlgHom.comp_apply, laurentToEulerPoly_T]
      rw [Ideal.Quotient.mkₐ_eq_mk]
    rw [h1, hmon a 0]
    have hcoord0 : coord 0 = 0 := map_zero coord
    have hfs : familySeries degx (effMonomialCone (BW := J) Eff) hEff
        (fun s => if s = (coord 0, 0) then 1 else 0) = 1 := by
      rw [hcoord0]
      exact familySeries_one degx (effMonomialCone (BW := J) Eff) hEff
    rw [hfs, map_one]
    simp
  have hmon_eval : ∀ (d : Γ) (m : J →₀ ℕ),
      Ξ (eulerStageMonomial ω degx pos n d m) =
        LaurentPolynomial.C (π (familySeries degx (effMonomialCone (BW := J) Eff) hEff
          (fun s => if s = (coord d, m) then 1 else 0))) := by
    intro d m
    rw [eulerStageMonomial_def]
    have hmk : Ideal.Quotient.mk (novikovFiltration ω degx pos n)
        (eulerPolyMonomial Γ degx 0 d *
          ((m.toMultiset.sort (· ≤ ·)).map (eulerPolyVar Γ degx)).prod) =
        (Ideal.Quotient.mk (novikovFiltration ω degx pos n)
          (eulerPolyMonomial Γ degx 0 d)) *
        (Ideal.Quotient.mk (novikovFiltration ω degx pos n)
          (((m.toMultiset.sort (· ≤ ·)).map (eulerPolyVar Γ degx)).prod)) := by
      rw [map_mul]
    rw [hmk, map_mul, hmon 0 d, LaurentPolynomial.T_zero, mul_one]
    have hprod_mk : Ideal.Quotient.mk (novikovFiltration ω degx pos n)
          (((m.toMultiset.sort (· ≤ ·)).map (eulerPolyVar Γ degx)).prod) =
        (((m.toMultiset.sort (· ≤ ·)).map (fun j =>
          Ideal.Quotient.mk (novikovFiltration ω degx pos n)
            (eulerPolyVar Γ degx j))).prod) := by
      rw [map_list_prod]
      simp only [List.map_map]
      rfl
    rw [hprod_mk]
    have hlist_apply :
        Ξ (((m.toMultiset.sort (· ≤ ·)).map (fun j =>
          Ideal.Quotient.mk (novikovFiltration ω degx pos n)
            (eulerPolyVar Γ degx j))).prod) =
        (((m.toMultiset.sort (· ≤ ·)).map (fun j =>
          LaurentPolynomial.C (π (familySeries degx (effMonomialCone (BW := J) Eff) hEff
            (fun s => if s = (0, Finsupp.single j 1) then 1 else 0))))).prod) := by
      rw [map_list_prod Ξ]
      simp only [List.map_map]
      congr 1
      exact List.map_congr_left fun j _ => hvar j
    rw [hlist_apply]
    have hC_map : ∀ (l : List (TwistSeries
        (familyTwist degx (effMonomialCone (BW := J) Eff) hEff))),
        (l.map (fun f => LaurentPolynomial.C (π f))).prod =
          LaurentPolynomial.C (π l.prod) := by
      intro l
      rw [map_list_prod π, map_list_prod LaurentPolynomial.C]
      simp only [List.map_map]
      rfl
    have hCprod :
        ((m.toMultiset.sort (· ≤ ·)).map (fun j =>
          LaurentPolynomial.C (π (familySeries degx (effMonomialCone (BW := J) Eff) hEff
            (fun s => if s = (0, Finsupp.single j 1) then 1 else 0))))).prod =
        LaurentPolynomial.C (π (((m.toMultiset.sort (· ≤ ·)).map (fun j =>
          familySeries degx (effMonomialCone (BW := J) Eff) hEff
            (fun s => if s = (0, Finsupp.single j 1) then 1 else 0))).prod)) := by
      let G : J → TwistSeries (familyTwist degx (effMonomialCone (BW := J) Eff) hEff) :=
        fun j => familySeries degx (effMonomialCone (BW := J) Eff) hEff
          (fun s => if s = (0, Finsupp.single j 1) then 1 else 0)
      let l : List J := m.toMultiset.sort (· ≤ ·)
      change (l.map (fun j => LaurentPolynomial.C (π (G j)))).prod =
        LaurentPolynomial.C (π (l.map G).prod)
      rw [show l.map (fun j => LaurentPolynomial.C (π (G j))) =
          (l.map G).map (fun f => LaurentPolynomial.C (π f)) by
        rw [List.map_map]
        rfl]
      exact hC_map _
    rw [hCprod, ← map_mul LaurentPolynomial.C, ← map_mul π]
    rw [familySeries_delta_mul_superMonomial_eq degx Eff hEff (hcoord d) m]
  have hreprX : (φ.baseChange (EulerStage ω degx pos n)).repr
      (∑ᶠ (p : Γ × (J →₀ ℕ)) (a : ℤ),
        (eulerStageMonomial ω degx pos n p.1 p.2 *
          laurentToEulerStage ω degx pos n (LaurentPolynomial.T a)) ⊗ₜ[ℂ] g p a) i =
      ∑ p ∈ P, ∑ a ∈ (hg p).toFinset,
        φ.repr (g p a) i • (eulerStageMonomial ω degx pos n p.1 p.2 *
          laurentToEulerStage ω degx pos n (LaurentPolynomial.T a)) := by
    rw [hXsum]
    simp only [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun p hp => ?_
    refine Finset.sum_congr rfl fun a ha => ?_
    exact Module.Basis.baseChange_repr_tmul (EulerStage ω degx pos n) φ _ (g p a) i
  have hcoeff_eval : (Ξ ((φ.baseChange (EulerStage ω degx pos n)).repr
        (∑ᶠ (p : Γ × (J →₀ ℕ)) (a : ℤ),
          (eulerStageMonomial ω degx pos n p.1 p.2 *
            laurentToEulerStage ω degx pos n (LaurentPolynomial.T a)) ⊗ₜ[ℂ] g p a) i)).coeff c =
      ∑ p ∈ P, φ.repr (g p c) i • π (familySeries degx
        (effMonomialCone (BW := J) Eff) hEff
          (fun s => if s = (coord p.1, p.2) then 1 else 0)) := by
    rw [hreprX]
    simp only [map_sum, map_smul]
    simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      AddMonoidAlgebra.coeff_smul_apply]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hinner : ∀ a ∈ (hg p).toFinset,
        (Ξ (eulerStageMonomial ω degx pos n p.1 p.2 *
            laurentToEulerStage ω degx pos n (LaurentPolynomial.T a))).coeff c =
          if a = c then π (familySeries degx (effMonomialCone (BW := J) Eff) hEff
            (fun s => if s = (coord p.1, p.2) then 1 else 0)) else 0 := by
      intro a ha
      rw [map_mul, hmon_eval p.1 p.2, hT_eval a, LaurentPolynomial.coeff_C_mul_T]
    -- sum over a collapses to c
    have hsum_a : (∑ a ∈ (hg p).toFinset, φ.repr (g p a) i •
          (Ξ (eulerStageMonomial ω degx pos n p.1 p.2 *
            laurentToEulerStage ω degx pos n (LaurentPolynomial.T a))).coeff c) =
        φ.repr (g p c) i • π (familySeries degx (effMonomialCone (BW := J) Eff) hEff
          (fun s => if s = (coord p.1, p.2) then 1 else 0)) := by
      trans ∑ a ∈ (hg p).toFinset, φ.repr (g p a) i •
          (if a = c then π (familySeries degx (effMonomialCone (BW := J) Eff) hEff
            (fun s => if s = (coord p.1, p.2) then 1 else 0)) else 0)
      · refine Finset.sum_congr rfl fun a ha => ?_
        rw [hinner a ha]
      rw [Finset.sum_eq_single c]
      · rw [ite_eq_left rfl]
      · intro a ha hne
        rw [ite_eq_right hne, smul_zero]
      · intro hcnot
        have hgc : g p c = 0 := by
          by_contra hne
          exact hcnot ((Set.Finite.mem_toFinset (hg p)).mpr hne)
        simp only [map_zero, Finsupp.zero_apply, hgc, zero_smul]
    simpa using hsum_a
  let F : Lam × (J →₀ ℕ) → ℂ := fun s' =>
    ∑ d ∈ (hfib s'.1).toFinset, φ.repr (g (d, s'.2) c) i
  let H : TwistSeries (familyTwist degx (effMonomialCone (BW := J) Eff) hEff) :=
    ∑ p ∈ P, (φ.repr (g p c) i) •
      familySeries degx (effMonomialCone (BW := J) Eff) hEff
        (fun s => if s = (coord p.1, p.2) then 1 else 0)
  have coeff_sum_ts : ∀ (S : Finset (Γ × (J →₀ ℕ)))
      (f : Γ × (J →₀ ℕ) → TwistSeries
        (familyTwist degx (effMonomialCone (BW := J) Eff) hEff))
      (q1 : Lam × (J →₀ ℕ)),
      (∑ p ∈ S, f p).coeff q1 = ∑ p ∈ S, (f p).coeff q1 := by
    intro S f q1
    induction S using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, TwistSeries.coeff_add, ih]
  have hH_eq_F : π H = π (familySeries degx (effMonomialCone (BW := J) Eff) hEff F) := by
    have hsub : π (H - familySeries degx (effMonomialCone (BW := J) Eff) hEff F) = 0 := by
      rw [hπ]
      intro q hq
      have hqmem := ((familyTwist degx (effMonomialCone (BW := J) Eff) hEff).mem_anti s q).mp hq
      obtain ⟨hq1K, -, hqsum⟩ := hqmem
      have hq1A : q.1 ∈ effMonomialCone (BW := J) Eff :=
        (familyTwist_mem_K degx (effMonomialCone (BW := J) Eff) hEff q.1).mp hq1K
      rw [sub_eq_add_neg, TwistSeries.coeff_add, TwistSeries.coeff_neg]
      have hEq : H.coeff q.1 =
          (familySeries degx (effMonomialCone (BW := J) Eff) hEff F).coeff q.1 := by
        by_cases hgood : (familyTwist degx (effMonomialCone (BW := J) Eff) hEff).good q.1
        · have hHcoeff : H.coeff q.1 =
              ∑ p ∈ P, (φ.repr (g p c) i) *
                (if q.1 = (coord p.1, p.2) then (1 : ℂ) else 0) := by
            dsimp only [H]
            rw [coeff_sum_ts]
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [TwistSeries.coeff_smul, familySeries_coeff, ite_eq_left ⟨hq1K, hgood⟩]
          have hFcoeff : (familySeries degx (effMonomialCone (BW := J) Eff) hEff F).coeff q.1 =
              F q.1 := by
            rw [familySeries_coeff, ite_eq_left ⟨hq1K, hgood⟩]
          have hPfin_fibre : ∀ d ∈ (hfib q.1.1).toFinset,
              (d, q.1.2) ∈ P := by
            intro d hd
            by_contra hnot
            have hcoord : coord d = q.1.1 := (hfib q.1.1).mem_toFinset.mp hd
            have hstage0 : eulerStageMonomial ω degx pos n d q.1.2 = 0 :=
              hPzero (d, q.1.2) hnot
            have hmon0 := hmon_eval d q.1.2
            rw [hstage0, map_zero] at hmon0
            have hpi0 : π (familySeries degx (effMonomialCone (BW := J) Eff) hEff
                (fun s0 => if s0 = (coord d, q.1.2) then 1 else 0)) = 0 := by
              have hc := congrArg (fun f : LaurentPolynomial A => f.coeff 0) hmon0
              simpa [LaurentPolynomial.C_apply] using hc.symm
            have hcoeff0 := (hπ _).mp hpi0 q hq
            have hdelta1 : (familySeries degx (effMonomialCone (BW := J) Eff) hEff
                (fun s0 => if s0 = (coord d, q.1.2) then 1 else 0)).coeff q.1 = 1 := by
              rw [familySeries_coeff, ite_eq_left ⟨hq1K, hgood⟩]
              have hqeq : q.1 = (coord d, q.1.2) := Prod.ext hcoord.symm rfl
              rw [ite_eq_left hqeq]
            rw [hdelta1] at hcoeff0
            exact one_ne_zero hcoeff0
          have hsumfib : (∑ p ∈ P, (φ.repr (g p c) i) *
                (if q.1 = (coord p.1, p.2) then (1 : ℂ) else 0)) =
              ∑ d ∈ (hfib q.1.1).toFinset, φ.repr (g (d, q.1.2) c) i := by
            let fib := (hfib q.1.1).toFinset
            let fmap : Γ → Γ × (J →₀ ℕ) := fun d => (d, q.1.2)
            have hinj : Function.Injective fmap := by
              intro d1 d2 h; exact (Prod.mk.inj h).1
            have hsubimg : fib.image fmap ⊆ P := by
              intro p hp
              obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hp
              exact hPfin_fibre d hd
            have hzero_out : ∀ p ∈ P, p ∉ fib.image fmap →
                (φ.repr (g p c) i) *
                  (if q.1 = (coord p.1, p.2) then (1 : ℂ) else 0) = 0 := by
              intro p hp hnot
              by_contra hne
              have hcond : q.1 = (coord p.1, p.2) := by
                by_contra hnc
                exact hne (by rw [ite_eq_right hnc, mul_zero])
              have hp2 : p.2 = q.1.2 := ((Prod.ext_iff.mp hcond).2).symm
              have hp1coord : coord p.1 = q.1.1 := ((Prod.ext_iff.mp hcond).1).symm
              have hp1fib : p.1 ∈ fib := by
                exact (hfib q.1.1).mem_toFinset.mpr hp1coord
              have hmemimage : p ∈ fib.image fmap := by
                refine Finset.mem_image.mpr ⟨p.1, hp1fib, ?_⟩
                exact Prod.ext rfl hp2.symm
              exact hnot hmemimage
            have hsum_image : (∑ p ∈ P, (φ.repr (g p c) i) *
                  (if q.1 = (coord p.1, p.2) then (1 : ℂ) else 0)) =
                ∑ p ∈ fib.image fmap, (φ.repr (g p c) i) *
                  (if q.1 = (coord p.1, p.2) then (1 : ℂ) else 0) :=
              (Finset.sum_subset hsubimg hzero_out).symm
            rw [hsum_image, Finset.sum_image (fun d1 _ d2 _ h => hinj h)]
            refine Finset.sum_congr rfl fun d hd => ?_
            have hcoord : coord d = q.1.1 := (hfib q.1.1).mem_toFinset.mp hd
            have hcond : q.1 = (coord d, q.1.2) := Prod.ext hcoord.symm rfl
            dsimp only [fmap]
            rw [ite_eq_left hcond, mul_one]
          rw [hHcoeff, hFcoeff, hsumfib]
        · have hH0 : H.coeff q.1 = 0 := by
            dsimp only [H]
            rw [coeff_sum_ts]
            refine Finset.sum_eq_zero fun p hp => ?_
            rw [TwistSeries.coeff_smul, familySeries_coeff,
              ite_eq_right (fun hcontra => hgood hcontra.2), mul_zero]
          have hF0 : (familySeries degx (effMonomialCone (BW := J) Eff) hEff F).coeff q.1 = 0 := by
            rw [familySeries_coeff, ite_eq_right (fun hcontra => hgood hcontra.2)]
          rw [hH0, hF0]
      rw [hEq, add_neg_cancel]
    rw [map_sub] at hsub
    exact sub_eq_zero.mp hsub
  have hpi_H : (Ξ ((φ.baseChange (EulerStage ω degx pos n)).repr
        (∑ᶠ (p : Γ × (J →₀ ℕ)) (a : ℤ),
          (eulerStageMonomial ω degx pos n p.1 p.2 *
            laurentToEulerStage ω degx pos n (LaurentPolynomial.T a)) ⊗ₜ[ℂ] g p a) i)).coeff c =
      π H := by
    rw [hcoeff_eval]
    have hmap : π H = ∑ p ∈ P, φ.repr (g p c) i •
        π (familySeries degx (effMonomialCone (BW := J) Eff) hEff
          (fun s => if s = (coord p.1, p.2) then 1 else 0)) := by
      dsimp only [H]
      rw [map_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [map_smul]
    exact hmap.symm
  rw [hpi_H, hH_eq_F]

/-- A stage element with coefficients of one parity in each coordinate: the sign automorphisms of
the stage act on the coordinate by the sign of that parity. -/
theorem eulerStageTwist_family_coeff {Γ J H I : Type} [AddCommMonoid Γ] [LinearOrder J]
    [Ring H] [Algebra ℂ H] [Fintype I]
    (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
    (hω : ∀ n : ℕ, {d | ω d < n}.Finite) (hpos : ∀ n, {j | pos j ≤ n}.Finite)
    (degΓ : Γ →+ ℤ) (hdeg : ∀ d, Even (degΓ d)) (n : ℕ)
    (φ : Module.Basis I ℂ H) (g : Γ × (J →₀ ℕ) → ℤ → H)
    (hg : ∀ p, (Function.support (g p)).Finite) (i : I) (ε : ℤ)
    (hpar : ∀ p a, φ.repr (g p a) i ≠ 0 →
      (Odd ε ↔ Odd (p.2.sum fun j k => (k : ℤ) * degx j))) (r : ℤ) :
    eulerStageTwist ω degx pos degΓ r n
      ((φ.baseChange (EulerStage ω degx pos n)).repr
        (∑ᶠ (p : Γ × (J →₀ ℕ)) (a : ℤ),
          (eulerStageMonomial ω degx pos n p.1 p.2 *
            laurentToEulerStage ω degx pos n (LaurentPolynomial.T a)) ⊗ₜ[ℂ] g p a) i) =
      (if Odd r ∧ Odd ε then (-1 : ℂ) else 1) •
        (φ.baseChange (EulerStage ω degx pos n)).repr
          (∑ᶠ (p : Γ × (J →₀ ℕ)) (a : ℤ),
            (eulerStageMonomial ω degx pos n p.1 p.2 *
              laurentToEulerStage ω degx pos n (LaurentPolynomial.T a)) ⊗ₜ[ℂ] g p a) i := by
  classical
  obtain ⟨P, hPzero, hXsum⟩ := stageFamily_finsum_eq_sum
    ω degx pos hω hpos n g hg
  have hTwist_list : ∀ (w : List J),
      eulerKoszulTwist degx degΓ r ((w.map (eulerPolyVar Γ degx)).prod) =
        ((-1 : ℂ) ^ (r * (w.map (fun j => if Odd (degx j) then (1 : ℤ) else 0)).sum)) •
          (w.map (eulerPolyVar Γ degx)).prod := by
    intro w
    induction w with
    | nil => simp
    | cons j w ih =>
        rw [List.map_cons, List.prod_cons, map_mul, ih, eulerKoszulTwist_eulerPolyVar]
        rw [List.map_cons, List.sum_cons]
        by_cases hodd : Odd (degx j)
        · rw [ite_eq_left hodd]
          rw [ite_eq_left hodd, smul_mul_smul_comm]
          congr 1
          rw [← zpow_add₀ (neg_ne_zero.mpr one_ne_zero)]
          congr 1
          ring
        · rw [ite_eq_right hodd, ite_eq_right hodd]
          simp only [zero_add]
          calc eulerPolyVar Γ degx j *
                ((-1 : ℂ) ^ (r * (w.map (fun j => if Odd (degx j) then (1 : ℤ) else 0)).sum) •
                  (w.map (eulerPolyVar Γ degx)).prod)
              = ((1 : ℂ) • eulerPolyVar Γ degx j) *
                  (((-1 : ℂ) ^ (r * (w.map (fun j => if Odd (degx j) then (1 : ℤ) else 0)).sum)) •
                    (w.map (eulerPolyVar Γ degx)).prod) := by rw [one_smul]
            _ = ((1 : ℂ) * ((-1 : ℂ) ^ (r * (w.map (fun j =>
                    if Odd (degx j) then (1 : ℤ) else 0)).sum))) •
                  (eulerPolyVar Γ degx j * (w.map (eulerPolyVar Γ degx)).prod) :=
                smul_mul_smul_comm _ _ _ _
            _ = ((-1 : ℂ) ^ (r * (w.map (fun j => if Odd (degx j) then (1 : ℤ) else 0)).sum)) •
                  (eulerPolyVar Γ degx j * (w.map (eulerPolyVar Γ degx)).prod) := by
                rw [one_mul]
  have hmk_smul : ∀ (c : ℂ) (x : EulerPoly Γ degx),
      Ideal.Quotient.mk (novikovFiltration ω degx pos n) (c • x) =
        c • Ideal.Quotient.mk (novikovFiltration ω degx pos n) x := by
    intro c x
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    rfl
  have hTwist_mon : ∀ (d : Γ) (m : J →₀ ℕ),
      eulerStageTwist ω degx pos degΓ r n (eulerStageMonomial ω degx pos n d m) =
        ((-1 : ℂ) ^ (r * (bulkOddExp degx m : ℤ))) •
          eulerStageMonomial ω degx pos n d m := by
    intro d m
    rw [eulerStageMonomial_def, eulerStageTwist_mk]
    have hmon_even : ((-1 : ℂ) ^ (r * degΓ d)) = 1 := by
      apply Even.neg_one_zpow
      obtain ⟨k, hk⟩ := hdeg d
      exact ⟨r * k, by rw [hk]; ring⟩
    have hsum : ((m.toMultiset.sort (· ≤ ·)).map
        (fun j => if Odd (degx j) then (1 : ℤ) else 0)).sum =
        (bulkOddExp degx m : ℤ) := by
      have hsort : ((m.toMultiset.sort (· ≤ ·) : List J) : Multiset J) =
          Finsupp.toMultiset m := by
        rw [Multiset.sort_eq]
      rw [sum_map_of_toMultiset_eq_int _ m _ hsort]
      rw [bulkOddExp_def]
      push_cast
      refine Finsupp.sum_congr fun i n => ?_
      by_cases hodd : Odd (degx i) <;> simp [hodd]
    have htw : eulerKoszulTwist degx degΓ r
        (eulerPolyMonomial Γ degx 0 d *
          ((m.toMultiset.sort (· ≤ ·)).map (eulerPolyVar Γ degx)).prod) =
        ((-1 : ℂ) ^ (r * (bulkOddExp degx m : ℤ))) •
          (eulerPolyMonomial Γ degx 0 d *
            ((m.toMultiset.sort (· ≤ ·)).map (eulerPolyVar Γ degx)).prod) := by
      rw [map_mul, eulerKoszulTwist_eulerPolyMonomial,
        hTwist_list (m.toMultiset.sort (· ≤ ·)), hsum, smul_mul_smul_comm,
        hmon_even, one_mul]
    rw [htw, hmk_smul]
  have hreprX : (φ.baseChange (EulerStage ω degx pos n)).repr
      (∑ᶠ (p : Γ × (J →₀ ℕ)) (a : ℤ),
        (eulerStageMonomial ω degx pos n p.1 p.2 *
          laurentToEulerStage ω degx pos n (LaurentPolynomial.T a)) ⊗ₜ[ℂ] g p a) i =
      ∑ p ∈ P, ∑ a ∈ (hg p).toFinset,
        φ.repr (g p a) i • (eulerStageMonomial ω degx pos n p.1 p.2 *
          laurentToEulerStage ω degx pos n (LaurentPolynomial.T a)) := by
    rw [hXsum]
    simp only [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun p hp => ?_
    refine Finset.sum_congr rfl fun a ha => ?_
    exact Module.Basis.baseChange_repr_tmul (EulerStage ω degx pos n) φ _ (g p a) i
  let X : Γ × (J →₀ ℕ) → ℤ → EulerStage ω degx pos n := fun p a =>
    eulerStageMonomial ω degx pos n p.1 p.2 *
      laurentToEulerStage ω degx pos n (LaurentPolynomial.T a)
  let cε : ℂ := if Odd r ∧ Odd ε then (-1 : ℂ) else 1
  let S : EulerStage ω degx pos n :=
    (φ.baseChange (EulerStage ω degx pos n)).repr
      (∑ᶠ (p : Γ × (J →₀ ℕ)) (a : ℤ),
        (eulerStageMonomial ω degx pos n p.1 p.2 *
          laurentToEulerStage ω degx pos n (LaurentPolynomial.T a)) ⊗ₜ[ℂ] g p a) i
  change eulerStageTwist ω degx pos degΓ r n S = cε • S
  have hS : S = ∑ p ∈ P, ∑ a ∈ (hg p).toFinset, φ.repr (g p a) i • X p a := by
    change (φ.baseChange (EulerStage ω degx pos n)).repr
      (∑ᶠ (p : Γ × (J →₀ ℕ)) (a : ℤ),
        (eulerStageMonomial ω degx pos n p.1 p.2 *
          laurentToEulerStage ω degx pos n (LaurentPolynomial.T a)) ⊗ₜ[ℂ] g p a) i = _
    exact hreprX
  rw [hS]
  have hTwist_sum :
      eulerStageTwist ω degx pos degΓ r n
          (∑ p ∈ P, ∑ a ∈ (hg p).toFinset, φ.repr (g p a) i • X p a) =
        ∑ p ∈ P, ∑ a ∈ (hg p).toFinset,
          φ.repr (g p a) i •
            eulerStageTwist ω degx pos degΓ r n (X p a) := by
    simp only [map_sum, map_smul]
  have hsmul_mul : ∀ (c : ℂ) (x y : EulerStage ω degx pos n),
      (c • x) * y = c • (x * y) := by
    intro c x y
    simpa using smul_mul_smul_comm c (1 : ℂ) x y
  have hterm : ∀ p a,
      φ.repr (g p a) i •
          eulerStageTwist ω degx pos degΓ r n (X p a) =
        cε • (φ.repr (g p a) i • X p a) := by
    intro p a
    by_cases hzero : φ.repr (g p a) i = 0
    · rw [hzero]
      simp
    · have hpar' : Odd ε ↔ Odd (p.2.sum fun j k => (k : ℤ) * degx j) :=
        hpar p a hzero
      have hbe : Odd (p.2.sum fun j k => (k : ℤ) * degx j) ↔
          Odd (bulkOddExp degx p.2) := bulkOddExp_parity degx p.2
      have hsc : ((-1 : ℂ) ^ (r * (bulkOddExp degx p.2 : ℤ))) = cε := by
        by_cases hr : Odd r <;> by_cases he : Odd ε
        · have hb : Odd (bulkOddExp degx p.2) := hbe.mp (hpar'.mp he)
          have hprod : Odd (r * (bulkOddExp degx p.2 : ℤ)) :=
            Int.odd_mul.mpr ⟨hr, (Int.odd_natCast (bulkOddExp degx p.2)).mpr hb⟩
          rw [Odd.neg_one_zpow hprod]
          simp [cε, hr, he]
        · have hnotb : ¬ Odd (bulkOddExp degx p.2) := by
            intro hb
            exact he (hpar'.mpr (hbe.mpr hb))
          have hprod : Even (r * (bulkOddExp degx p.2 : ℤ)) := by
            rw [← Int.not_odd_iff_even, Int.odd_mul]
            rintro ⟨-, hbo⟩
            exact hnotb ((Int.odd_natCast (bulkOddExp degx p.2)).mp hbo)
          rw [Even.neg_one_zpow hprod]
          simp [cε, hr, he]
        · have hprod : Even (r * (bulkOddExp degx p.2 : ℤ)) := by
            rw [← Int.not_odd_iff_even, Int.odd_mul]
            rintro ⟨hro, -⟩
            exact hr hro
          rw [Even.neg_one_zpow hprod]
          simp [cε, hr, he]
        · have hprod : Even (r * (bulkOddExp degx p.2 : ℤ)) := by
            rw [← Int.not_odd_iff_even, Int.odd_mul]
            rintro ⟨hro, -⟩
            exact hr hro
          rw [Even.neg_one_zpow hprod]
          simp [cε, hr, he]
      rw [show X p a = eulerStageMonomial ω degx pos n p.1 p.2 *
          laurentToEulerStage ω degx pos n (LaurentPolynomial.T a) from rfl]
      rw [map_mul, hTwist_mon p.1 p.2, eulerStageTwist_laurentToEulerStage]
      rw [hsmul_mul, hsc]
      rw [smul_comm]
  rw [hTwist_sum]
  rw [Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun a ha => hterm p a]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.smul_sum]

end HodgeAtoms

