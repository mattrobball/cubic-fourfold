module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.stage_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.exp_modes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.poly_uniqueness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.stage_flow

public section

open scoped BigOperators

namespace HodgeAtoms.QRR

/-- Untwisting on a stage: if numerical correlators `G`, polynomial in `λ⁻¹` and `u`, satisfy the flow
equation, and the negative modes of `J 0` are the series of the correlators at `u = 1` at its
nonnegative modes, then the negative modes of `exp (-A) (J 0)` are the series of the correlators at
`u = 0` at its nonnegative modes. Here `A` is the operator with matrix
`(-1) ^ (j + 1) P j a b` and `J r` are the modes of `A ^ r (J 0)`. -/
theorem stage_untwisting {S I Γ : Type*} [Ring S] [Algebra ℂ S] [Fintype I] [AddCommMonoid Γ]
    [DecidableEq Γ] {PS : ZMod 2 → AddSubgroup S} (hP : IsSuperParity PS)
    (hPc : ∀ a (c : ℂ) x, x ∈ PS a → c • x ∈ PS a)
    (ε : S) (hεc : ∀ s, ε * s = s * ε) (hεP : ε ∈ PS 0)
    (Dn : Finset Γ) (h0 : 0 ∈ Dn) (hDn : ∀ a b, a + b ∈ Dn → a ∈ Dn ∧ b ∈ Dn) (Q : Γ → S)
    (hQ0 : Q 0 = 1) (hQ : ∀ d, d ∉ Dn → Q d = 0) (hQm : ∀ a b, Q a * Q b = Q (a + b))
    (hQc : ∀ d s, Q d * s = s * Q d)
    (sp : Γ → Finset (Γ × Γ)) (hsp : ∀ d x, x ∈ sp d ↔ x.1 + x.2 = d)
    {𝔫 : AddSubgroup S} (h𝔫 : ∀ x y, x ∈ 𝔫 → x * y ∈ 𝔫) (L : ℕ) (hL : 1 ≤ L)
    (h𝔫L : ∀ l : List S, L ≤ l.length → (∀ x ∈ l, x ∈ 𝔫) → l.prod = 0)
    (dg : I → ℤ) (N : ℕ) (hN : 1 ≤ N) (P : ℕ → I → I → Polynomial ℂ)
    (hPN : ∀ j a b, N < j → Polynomial.aeval ε (P j a b) = 0)
    (hP𝔫 : ∀ j a b, Polynomial.aeval ε (P j a b) ∈ 𝔫)
    (hPodd : ∀ j a b, Odd j → j ≠ 1 → P j a b = 0)
    (hPp : ∀ j a b, P j a b ≠ 0 → (dg a : ZMod 2) = dg b)
    (e : I → ℂ) (hep : ∀ b, e b ≠ 0 → (dg b : ZMod 2) = 0)
    (G : ∀ n, Γ → (Fin n → I) → (Fin n → ℕ) → ℕ × I → Polynomial (Polynomial ℂ))
    (hGs : ∀ n d (w : Fin n → I) (k : Fin n → ℕ) o (σ : Equiv.Perm (Fin n)),
      G n d (w ∘ σ) (k ∘ σ) o = bulkKoszulSign (fun i => dg (w i)) σ • G n d w k o)
    (hGp : ∀ n d (w : Fin n → I) (k : Fin n → ℕ) (o : ℕ × I), G n d w k o ≠ 0 →
      (Odd (oddCount fun i => dg (w i)) ↔ Odd (dg o.2)))
    (B : ℕ) (hB : 0 < B)
    (hGB : ∀ n, n ≤ L + 1 → ∀ d ∈ Dn, ∀ w k o r, B ≤ k r + 1 → G n d w k o = 0)
    (hG : ∀ m (w : Fin m → I) (k : Fin m → ℕ) (q : ℕ) (b : I), ∀ d ∈ Dn, ∃ N₀, ∀ M, N₀ ≤ M →
      Polynomial.derivative (G m d w k (q, b)) =
      ∑ j ∈ Finset.range M,
        (∑ μ, (∑ b', Polynomial.C (P j μ b') * Polynomial.C (Polynomial.C (e b'))) *
            G (m + 1) d (Fin.cons (α := fun _ => I) μ w)
            (Fin.cons (α := fun _ => ℕ) j k) (q, b) -
          (∑ r, if 1 ≤ k r + j then ∑ μ, Polynomial.C (P j μ (w r)) *
            G m d (Function.update w r μ) (Function.update k r (k r + j - 1)) (q, b) else 0) -
          (if 1 ≤ q + j then ∑ b', Polynomial.C (P j b b') * G m d w k (q + j - 1, b') else 0) +
          ∑ dd ∈ sp d, ∑ m' ∈ Finset.range (j - 1), (-1) ^ m' * ∑ Y : Finset (Fin m),
            (((-1 : ℤ) ^ inversionCount (fun i => dg (w i)) Y Yᶜ : ℤ) : Polynomial (Polynomial ℂ)) *
            ∑ μ, (∑ b', Polynomial.C (P j μ b') * G Y.card dd.1
              (fun i => w (Y.orderEmbOfFin rfl i)) (fun i => k (Y.orderEmbOfFin rfl i)) (m', b')) *
              G (Yᶜ.card + 1) dd.2
                (Fin.cons (α := fun _ => I) μ (fun i => w (Yᶜ.orderEmbOfFin rfl i)))
                (Fin.cons (α := fun _ => ℕ) (j - 2 - m') (fun i => k (Yᶜ.orderEmbOfFin rfl i)))
                (q, b)) +
      2 * ∑ b', Polynomial.C (P 1 b b') * G m d w k (q, b') -
      if d = 0 then ∑ r : Fin m, (if m = 1 then
        (if k r = 0 ∧ q = 0 then Polynomial.C (P 0 b (w r)) else 0) else 0) else 0)
    (J : ℕ → ℤ → I → S) (hJ : ∀ r k a, J (r + 1) k a = ∑ j ∈ Finset.range (N + 1), ∑ b,
      (((-1 : ℤ) ^ (j + 1)) • Polynomial.aeval ε (P j a b)) * J r (k + 1 - (j : ℤ)) b)
    (M : ℕ) (hJM : ∀ k a, J M k a = 0) (hJP : ∀ k a, J 0 k a ∈ PS (dg a))
    (hJn : ∀ (k : ℕ) a, J 0 k a - (if k = 1 then algebraMap ℂ S (e a) else 0) ∈ 𝔫)
    (hJ0 : ∀ (q : ℕ) b, J 0 (-(q : ℤ) - 1) b = wordSeries (fun l : Fin B × I => dg l.2) L
      (fun m w => ∑ d ∈ Dn, Q d * Polynomial.aeval ε
        ((G m d (fun i => (w i).2) (fun i => ((w i).1 : ℕ)) (q, b)).eval 1))
      (fun l => ((-1 : ℤ) ^ (l.1 : ℕ)) •
        (J 0 ((l.1 : ℕ) : ℤ) l.2 - if (l.1 : ℕ) = 1 then algebraMap ℂ S (e l.2) else 0)))
    (q : ℕ) (b : I) :
    ∑ r ∈ Finset.range M, ((-1) ^ r * (r.factorial : ℂ)⁻¹) • J r (-(q : ℤ) - 1) b =
      wordSeries (fun l : Fin B × I => dg l.2) L
        (fun m w => ∑ d ∈ Dn, Q d * Polynomial.aeval ε
          ((G m d (fun i => (w i).2) (fun i => ((w i).1 : ℕ)) (q, b)).eval 0))
        (fun l => ((-1 : ℤ) ^ (l.1 : ℕ)) •
          (∑ r ∈ Finset.range M, ((-1) ^ r * (r.factorial : ℂ)⁻¹) • J r ((l.1 : ℕ) : ℤ) l.2 -
            if (l.1 : ℕ) = 1 then algebraMap ℂ S (e l.2) else 0)) := by
  classical
  obtain ⟨P', hP'⟩ : ∃ P' : ZMod 2 → AddSubgroup (Polynomial S),
      ∀ a f, f ∈ P' a ↔ ∀ n, f.coeff n ∈ PS a :=
    ⟨fun a =>
      { carrier := {f | ∀ n, f.coeff n ∈ PS a}
        zero_mem' := fun n => by rw [Polynomial.coeff_zero]; exact zero_mem _
        add_mem' := fun ha hb n => by rw [Polynomial.coeff_add]; exact add_mem (ha n) (hb n)
        neg_mem' := fun ha n => by rw [Polynomial.coeff_neg]; exact neg_mem (ha n) },
      fun _ _ => Iff.rfl⟩
  -- the matrices of the operator over the stage and over the polynomial ring
  let p₀ : ℕ → I → I → S := fun j a b => ((-1 : ℤ) ^ (j + 1)) • Polynomial.aeval ε (P j a b)
  let p : ℕ → I → I → Polynomial S := fun j a b =>
    ((-1 : ℤ) ^ (j + 1)) • stageHom ε (Polynomial.C (P j a b))
  let e' : I → Polynomial S := fun b => stageHom ε (Polynomial.C (Polynomial.C (e b)))
  have hpC : ∀ j a b, p j a b = Polynomial.C (p₀ j a b) := fun j a b => by
    simp only [p, p₀, stageHom_C, map_zsmul]
  have heC : ∀ b, e' b = Polynomial.C (algebraMap ℂ S (e b)) := fun b => by
    simp only [e', stageHom_C, Polynomial.aeval_C]
  have hpc₀ : ∀ j a b s, p₀ j a b * s = s * p₀ j a b := fun j a b s => by
    simp only [p₀, smul_mul_assoc, mul_smul_comm, aeval_central ε hεc]
  have hp0 : ∀ j a b, p₀ j a b ∈ PS 0 := fun j a b => zsmul_mem (aeval_even hP hPc ε hεP _) _
  have hpp : ∀ j a b, p₀ j a b ≠ 0 → (dg a : ZMod 2) = dg b := fun j a b h =>
    hPp j a b fun h1 => h (by simp only [p₀, h1, map_zero, smul_zero])
  have hp𝔫 : ∀ j a b, p₀ j a b ∈ 𝔫 := fun j a b => zsmul_mem (hP𝔫 j a b) _
  have hPS : ∀ c : ℂ, algebraMap ℂ S c ∈ PS 0 := fun c => by
    rw [Algebra.algebraMap_eq_smul_one]
    exact hPc 0 c 1 hP.one_mem
  have h𝔫c : ∀ (c : ℂ) x, x ∈ 𝔫 → c • x ∈ 𝔫 := fun c x hx => by
    rw [Algebra.smul_def, Algebra.commutes]
    exact h𝔫 _ _ hx
  let K : ℤ → I → Polynomial S := expModes J M
  have hJz := modes_eventually_zero J N p₀ hJ M hJM
  have hKc : ∀ k a n, (K k a).coeff n = ((-1) ^ n * (n.factorial : ℂ)⁻¹) • J n k a :=
    fun k a n => coeff_expModes J M k a (fun r hr => hJz r hr k a) n
  have hJr := modes_parity J N p₀ hJ hP hp0 hpp hJP
  -- the letters
  let τ : Fin B × I → Polynomial S := fun l => ((-1 : ℤ) ^ (l.1 : ℕ)) •
    (K ((l.1 : ℕ) : ℤ) l.2 - if (l.1 : ℕ) = 1 then e' l.2 else 0)
  have hτ𝔫 : ∀ l n, (τ l).coeff n ∈ 𝔫 := by
    intro l n
    simp only [τ]
    rw [Polynomial.coeff_smul, Polynomial.coeff_sub, hKc]
    refine zsmul_mem ?_ _
    cases n with
    | zero =>
      have h := hJn l.1 l.2
      have h1 : (if (l.1 : ℕ) = 1 then e' l.2 else 0).coeff 0 =
          if (l.1 : ℕ) = 1 then algebraMap ℂ S (e l.2) else 0 := by
        split_ifs
        · rw [heC, Polynomial.coeff_C_zero]
        · exact Polynomial.coeff_zero _
      rw [h1]
      simpa using h
    | succ n =>
      have h1 : (if (l.1 : ℕ) = 1 then e' l.2 else 0).coeff (n + 1) = 0 := by
        split_ifs
        · rw [heC, Polynomial.coeff_C_succ]
        · exact Polynomial.coeff_zero _
      rw [h1, sub_zero]
      exact h𝔫c _ _ (modes_mem J N p₀ hJ h𝔫 hp𝔫 n _ _)
  -- the structure constants
  let C₁ : ∀ n, (Fin n → I) → (Fin n → ℕ) → ℕ × I → Polynomial S := fun n w k o =>
    if n ≤ L + 1 then ∑ d ∈ Dn, Polynomial.C (Q d) * stageHom ε (G n d w k o) else 0
  let C₂ : ∀ m, (Fin m → Fin B × I) → ℕ × I → Polynomial S := fun m w o =>
    C₁ m (fun i => (w i).2) (fun i => ((w i).1 : ℕ)) o
  have hC₁ : ∀ n, n ≤ L + 1 → ∀ w k o, C₁ n w k o =
      ∑ d ∈ Dn, Polynomial.C (Q d) * stageHom ε (G n d w k o) := fun n hn w k o =>
    ite_eq_left hn
  have hC₁' : ∀ n, ¬ n ≤ L + 1 → ∀ w k o, C₁ n w k o = 0 := fun n hn w k o => ite_eq_right hn
  have hQC : ∀ d s, Polynomial.C (Q d) * s = s * Polynomial.C (Q d) := fun d =>
    C_central (Q d) (hQc d)
  have hflow : ∀ m, m ≤ L → ∀ (w : Fin m → Fin B × I) o, Polynomial.derivative (C₂ m w o) =
      -(∑ l : Fin B × I, (((-1 : ℤ) ^ ((l.1 : ℕ) + 1)) • ∑ b, p l.1 l.2 b * e' b) *
        C₂ (m + 1) (Fin.cons l w) o) +
      (∑ r, ∑ a : Fin B × I, (if ((w r).1 : ℕ) ≤ a.1 + 1 then
        ((-1 : ℤ) ^ ((a.1 : ℕ) + (w r).1)) • p (a.1 + 1 - (w r).1) a.2 (w r).2 else 0) *
          C₂ m (Function.update w r a) o) +
      (∑ i ∈ Finset.range (N + 1) ×ˢ Finset.univ,
        (if o.1 = 0 ∧ i.1 = 0 then 0 else -p i.1 o.2 i.2) * C₂ m w (o.1 + i.1 - 1, i.2)) -
      (∑ Y : Finset (Fin m),
        ((-1 : ℤ) ^ inversionCount ((fun l : Fin B × I => dg l.2) ∘ w) Y Yᶜ) •
          ∑ l : Fin B × I, (∑ x ∈ Finset.range N ×ˢ Finset.univ,
            (((-1 : ℤ) ^ ((l.1 : ℕ) + 1)) • p (l.1 + 2 + x.1) l.2 x.2) *
              C₂ Y.card (fun i => w (Y.orderEmbOfFin rfl i)) x) *
            C₂ (Yᶜ.card + 1) (Fin.cons l fun i => w (Yᶜ.orderEmbOfFin rfl i)) o) +
      ∑ r : Fin m, if m = 1 then
        (if ((w r).1 : ℕ) = 0 ∧ o.1 = 0 then -p 0 o.2 (w r).2 else 0) else 0 := by
    rintro m hm w ⟨q, b⟩
    have h := stage_flow (B := B) (Polynomial.derivative : Polynomial S →ₗ[S] _).toAddMonoidHom
      (stageHom ε : Polynomial (Polynomial ℂ) →+* Polynomial S) (stageHom_central ε hεc)
      (fun f => Polynomial.derivative f) (derivative_stageHom ε) Dn h0 hDn
      (fun d => Polynomial.C (Q d)) (by rw [hQ0, Polynomial.C_1])
      (fun d hd => by rw [hQ d hd, Polynomial.C_0]) (fun a b => by rw [← Polynomial.C_mul, hQm]) hQC
      (fun d x => Polynomial.derivative_C_mul (Q d) x) sp hsp N hN
      (fun j a b => Polynomial.C (P j a b))
      (fun j a b hj => (stageHom_C ε _).trans (by rw [hPN j a b hj, Polynomial.C_0]))
      (fun j a b hj hj1 => by rw [hPodd j a b hj hj1, Polynomial.C_0])
      (fun b => Polynomial.C (Polynomial.C (e b))) _ (fun _ _ => rfl) G L m hm
      (fun n hn d hd w k o r hr => hGB n hn d hd w k o r (le_trans hr (Nat.le_succ _)))
      (fun Y => (-1 : ℤ) ^ inversionCount (fun i => dg (w i).2) Y Yᶜ)
      (fun i => (w i).2) (fun i => ((w i).1 : ℕ)) q b (hG m _ _ q b) p (fun _ _ _ => rfl) C₁ hC₁
    have hcons : ∀ {n : ℕ} (l : Fin B × I) (v : Fin n → Fin B × I),
        C₂ (n + 1) (Fin.cons l v) = C₁ (n + 1) (Fin.cons (α := fun _ => I) l.2 fun i => (v i).2)
          (Fin.cons (α := fun _ => ℕ) (l.1 : ℕ) fun i => ((v i).1 : ℕ)) := by
      intro n l v
      simp only [C₂]
      funext o
      congr 1
      · exact Fin.comp_cons (fun x : Fin B × I => x.2) l v
      · exact Fin.comp_cons (fun x : Fin B × I => (x.1 : ℕ)) l v
    have hupd : ∀ (r : Fin m) (a : Fin B × I), C₂ m (Function.update w r a) =
        C₁ m (Function.update (fun i => (w i).2) r a.2)
          (Function.update (fun i => ((w i).1 : ℕ)) r (a.1 : ℕ)) := by
      intro r a
      simp only [C₂]
      funext o
      congr 1
      · exact Function.comp_update (fun x : Fin B × I => x.2) w r a
      · exact Function.comp_update (fun x : Fin B × I => (x.1 : ℕ)) w r a
    simp only [hcons, hupd]
    exact h
  have hB' : ∀ m (w : Fin m → Fin B × I) o r, B ≤ ((w r).1 : ℕ) + 1 → C₂ m w o = 0 := by
    intro m w o r hr
    by_cases hm : m ≤ L + 1
    · simp only [C₂]
      rw [hC₁ m hm]
      exact Finset.sum_eq_zero fun d hd => by rw [hGB m hm d hd _ _ _ r hr, map_zero, mul_zero]
    · exact hC₁' m hm _ _ _
  have key := negative_modes_eq_wordSeries (dg := dg) (hP.polynomial P' hP')
    (fun a x hx => (hP' _ _).mpr fun n => by
      rw [Polynomial.coeff_derivative, ← Nat.cast_succ, ← (Nat.cast_commute (n + 1) _).eq,
        ← nsmul_eq_mul]
      exact nsmul_mem ((hP' _ _).mp hx _) _)
    N p (fun j a b hj => by simp only [p, stageHom_C, hPN j a b hj, Polynomial.C_0, smul_zero])
    (fun j a b s => by rw [hpC, C_central _ (hpc₀ j a b)])
    (fun j a b => (hP' _ _).mpr fun n => by
      rw [hpC, Polynomial.coeff_C]
      split_ifs
      · exact hp0 j a b
      · exact zero_mem _)
    (fun j a b h => hpp j a b fun h1 => h (by rw [hpC, h1, Polynomial.C_0])) e'
    (fun b s => stageHom_central ε hεc _ s)
    (fun b => by rw [heC, Polynomial.derivative_C])
    (fun b => (hP' _ _).mpr fun n => by
      rw [heC, Polynomial.coeff_C]
      split_ifs
      · by_cases h : e b = 0
        · rw [h, map_zero]
          exact zero_mem _
        · rw [hep b h]
          exact hPS _
      · exact zero_mem _)
    (fun b h => hep b fun h1 => h (by rw [heC, h1, map_zero, Polynomial.C_0])) K
    (fun k a => (hP' _ _).mpr fun n => by
      rw [hKc]
      exact hPc _ _ _ (hJr n k a))
    (fun k a => by
      simp only [hpC]
      exact derivative_expModes J N p₀ hJ hpc₀ M hJM k a) C₂
    (fun m w o s => by
      by_cases hm : m ≤ L + 1
      · simp only [C₂]
        rw [hC₁ m hm, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [mul_assoc, stageHom_central ε hεc, ← mul_assoc, hQC, mul_assoc]
      · simp only [C₂]
        rw [hC₁' m hm, zero_mul, mul_zero])
    (fun m o => (isSuperSymmetric_iff _ _).mpr fun σ w => by
      by_cases hm : m ≤ L + 1
      · simp only [C₂]
        rw [hC₁ m hm, hC₁ m hm, Finset.smul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        have h := hGs m d (fun i => (w i).2) (fun i => ((w i).1 : ℕ)) o σ
        rw [show G m d (fun i => ((w ∘ σ) i).2) (fun i => (((w ∘ σ) i).1 : ℕ)) o = _ from h,
          map_zsmul, mul_smul_comm]
        rfl
      · simp only [C₂]
        rw [hC₁' m hm, hC₁' m hm, smul_zero])
    (fun m w o h => by
      by_cases hm : m ≤ L + 1
      · simp only [C₂] at h
        rw [hC₁ m hm] at h
        obtain ⟨d, _, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        exact hGp m d _ _ o fun h1 => hd (by rw [h1, map_zero, mul_zero])
      · exact absurd (hC₁' m hm _ _ _) h)
    hB hB' τ (fun _ => rfl) L hL
    (fun l hl => poly_prod_eq_zero L h𝔫L (l.map τ) (fun f hf n => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hf
      exact hτ𝔫 x n) (by rwa [List.length_map]))
    hflow
    (fun o => by
      rw [← evalNat_zero, ← evalNat_zero, map_wordSeries, evalNat_zero, hKc]
      rw [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, one_smul, hJ0 o.1 o.2]
      refine wordSeries_congr L _ _ _ _ (fun m hm w => ?_) fun l => ?_
      · simp only [C₂]
        rw [hC₁ m (by omega), map_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [map_mul, evalNat_C, evalNat_zero_stageHom]
      · simp only [τ]
        rw [map_zsmul, map_sub, evalNat_zero (K _ _), hKc, apply_ite (evalNat 0), map_zero, heC,
          evalNat_C]
        simp)
    (q, b)
  have h1 := congrArg (evalNat 1) key
  rw [evalNat_one_expModes, map_wordSeries] at h1
  rw [h1]
  refine wordSeries_congr L _ _ _ _ (fun m hm w => ?_) fun l => ?_
  · simp only [C₂]
    rw [hC₁ m (by omega), map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_mul, evalNat_C, evalNat_one_stageHom]
  · simp only [τ]
    rw [map_zsmul, map_sub, evalNat_one_expModes, apply_ite (evalNat 1), map_zero, heC, evalNat_C]

end HodgeAtoms.QRR
