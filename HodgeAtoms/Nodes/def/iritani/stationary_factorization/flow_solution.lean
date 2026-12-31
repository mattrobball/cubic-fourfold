module

public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_value
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.value_operations
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.value_shift
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring

public noncomputable section

open scoped Classical
open Polynomial

namespace HodgeAtoms

section

variable {G : Type*} [AddCommMonoid G] {T : TwistData G}
    {D I H : Type*} [LinearOrder I] [Ring H] [Module ℂ H]
    [AddCommMonoid D] [Fintype I] {Hc : ℤ → Submodule ℂ H} {wt rk : G →+ ℤ}
    {E : D → TwistSeries T} {S : I → D × (I →₀ ℕ) → ℕ → H} {b : Module.Basis I ℂ H}
    {deg : I → ℤ} {wD : D → ℤ}

/-- A solution of the factorization problem stays one under a change of exponents `Φ`, the
multiplication by a scalar series `γ`, and the multiplications by the exponentials of `ηu / z` and of
`ηr N / z`. Here `u` is the index of the unit, for which the string relation holds, and `r` that of
an even class for which the divisor relation with the operator `N` and the degrees `δ` holds; the
change of exponents has to multiply the Novikov monomial of `d` by the exponential of `δ d • ηr`. -/
theorem exists_factorPair_flow (h : SolutionData T Hc wt rk E S b deg wD) (u r : I)
    (hu : b u = 1) (hdu : deg u = 0) (hdr : Even (deg r))
    (hSu : ∀ t d (P : I →₀ ℕ) j, ((P u : ℂ) + 1) • S t (d, P + Finsupp.single u 1) j =
      if j = 0 then 0 else S t (d, P) (j - 1))
    (δ : D → ℂ) (N : H →ₗ[ℂ] H)
    (hSr : ∀ t d (P : I →₀ ℕ) j, ((P r : ℂ) + 1) • S t (d, P + Finsupp.single r 1) j =
      δ d • S t (d, P) j + if j = 0 then 0 else N (S t (d, P) (j - 1)))
    (heven : ∀ f : TwistSeries T, (∀ g, f.coeff g ≠ 0 → Even (wt g)) → ∀ s : TwistSeries T,
      s * f = f * s)
    (Φ : TwistKernel T T) (hΦrk : ∀ p q, p ∈ T.K → Φ.ker p q ≠ 0 → rk p ≤ rk q)
    (hΦwt : ∀ p q, p ∈ T.K → Φ.ker p q ≠ 0 → wt p = wt q)
    (ηu ηr γ : TwistSeries T) (hηu : ∀ g, ηu.coeff g ≠ 0 → 0 < rk g)
    (hηr : ∀ g, ηr.coeff g ≠ 0 → 0 < rk g) (hηuw : ∀ g, ηu.coeff g ≠ 0 → wt g = 2)
    (hηrw : ∀ g, ηr.coeff g ≠ 0 → wt g = 2 - deg r) (hγw : ∀ g, γ.coeff g ≠ 0 → wt g = 0)
    (hγ0 : γ.coeff 0 = 1)
    (hE : ∀ d g, (Φ.hom (E d)).coeff g =
      ∑ᶠ i : ℕ, ((i.factorial : ℂ)⁻¹ * δ d ^ i) * (E d * ηr ^ i).coeff g)
    {c : ℂ} {τ : G → H} {v : G → H[X]} (hp : FactorPair T Hc wt c τ v) :
    ∃ τ' v', FactorPair T Hc wt c τ' v' ∧ ∀ g, g ∈ T.K → T.good g → ∀ (z : ℤ) (M : ℕ), rk g < M →
      familyValue T E S b τ' v' g z =
        ∑ j ∈ Finset.range M, (j.factorial : ℂ)⁻¹ • ∑ i ∈ Finset.range M, (i.factorial : ℂ)⁻¹ •
          (N ^ i) (∑ p ∈ T.anti g, (T.sgn p.1 p.2 * (γ * ηu ^ j * ηr ^ i).coeff p.2) •
            ∑ q ∈ Φ.src p.1, Φ.ker q p.1 • familyValue T E S b τ v q (z + j + i)) := by
  have hof : ∀ (F : G → ℂ) (g : G), (∀ g, ¬ (g ∈ T.K ∧ T.good g) → F g = 0) →
      (TwistSeries.ofFun T F).coeff g = F g := by
    intro F g hF
    rw [TwistSeries.ofFun_coeff]
    by_cases hg : g ∈ T.K ∧ T.good g
    · exact ite_eq_left hg
    · rw [ite_eq_right hg, hF g hg]
  -- the coordinates of the given pair
  let x : I → TwistSeries T := fun i => TwistSeries.ofFun T fun g => b.repr (τ g) i
  let w : ℕ → I → TwistSeries T := fun k t => TwistSeries.ofFun T fun g => b.repr ((v g).coeff k) t
  have hx : ∀ i g, (x i).coeff g = b.repr (τ g) i := fun i g =>
    hof _ g fun g hg => by rw [hp.tau_supp g hg, map_zero, Finsupp.zero_apply]
  have hw : ∀ k t g, (w k t).coeff g = b.repr ((v g).coeff k) t := fun k t g =>
    hof _ g fun g hg => by rw [hp.v_supp g hg, coeff_zero, map_zero, Finsupp.zero_apply]
  have hxw : ∀ i g, (x i).coeff g ≠ 0 → wt g = 2 - deg i := fun i g hg => by
    rw [hx] at hg
    have := h.repr_deg _ _ (hp.tau_mem g) i hg
    omega
  have hfin : TwistFinite rk E x w := h.twistFinite τ v hp.tau_zero
  have hfinΦ := hfin.push Φ hΦrk
  -- the new coordinates
  let y : I → TwistSeries T := fun i => Φ.hom (x i)
  let y₁ : I → TwistSeries T := Function.update y r (y r + ηr)
  let y₂ : I → TwistSeries T := Function.update y₁ u (y₁ u + ηu)
  let w' : ℕ → I → TwistSeries T := fun k t => Φ.hom (w k t) * γ
  have hΦne : ∀ (f : TwistSeries T) g, (Φ.hom f).coeff g ≠ 0 →
      ∃ p ∈ T.K, Φ.ker p g ≠ 0 ∧ f.coeff p ≠ 0 := by
    intro f g hg
    have hgK : g ∈ T.K ∧ T.good g := by
      by_contra h1
      exact hg (TwistSeries.coeff_eq_zero _ g h1)
    rw [Φ.hom_coeff f hgK] at hg
    obtain ⟨p, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
    refine ⟨p, ?_, left_ne_zero_of_mul hne, right_ne_zero_of_mul hne⟩
    by_contra h1
    exact right_ne_zero_of_mul hne (f.coeff_eq_zero p fun h2 => h1 h2.1)
  have hyw : ∀ i g, (y i).coeff g ≠ 0 → wt g = 2 - deg i := fun i g hg => by
    obtain ⟨p, hpK, h1, h2⟩ := hΦne (x i) g hg
    rw [← hΦwt p g hpK h1, hxw i p h2]
  have hupd : ∀ (y : I → TwistSeries T) (i₀ : I) (η : TwistSeries T),
      (∀ i g, (y i).coeff g ≠ 0 → wt g = 2 - deg i) → (∀ g, η.coeff g ≠ 0 → wt g = 2 - deg i₀) →
      ∀ i g, (Function.update y i₀ (y i₀ + η) i).coeff g ≠ 0 → wt g = 2 - deg i := by
    intro y i₀ η hy hη i g hg
    by_cases hi : i = i₀
    · subst hi
      rw [Function.update_self, TwistSeries.coeff_add] at hg
      by_cases h1 : (y i).coeff g = 0
      · rw [h1, zero_add] at hg
        exact hη g hg
      · exact hy i g h1
    · rw [Function.update_of_ne hi] at hg
      exact hy i g hg
  have hy₁w := hupd y r ηr hyw hηrw
  have hy₂w := hupd y₁ u ηu hy₁w fun g hg => by rw [hηuw g hg, hdu, sub_zero]
  have hcu : ∀ i, y₁ i * y₁ u = y₁ u * y₁ i := fun i => heven (y₁ u) (fun g hg => by
    rw [hy₁w u g hg, hdu]
    exact even_two) _
  have hcr : ∀ i, y i * y r = y r * y i := fun i => heven (y r) (fun g hg => by
    rw [hyw r g hg]
    exact even_two.sub hdr) _
  have hηuc := heven ηu fun g hg => by
    rw [hηuw g hg]
    exact even_two
  have hηrc := heven ηr fun g hg => by
    rw [hηrw g hg]
    exact even_two.sub hdr
  have hγc := heven γ fun g hg => by
    rw [hγw g hg]
    exact Even.zero
  have hfin₁ : TwistFinite rk (fun d => Φ.hom (E d)) y (fun k t => Φ.hom (w k t)) := hfinΦ
  -- the new pair
  let τ' : G → H := fun g => ∑ i, (y₂ i).coeff g • b i
  let v' : G → H[X] := fun g => if g ∈ T.K ∧ T.good g then
    ∑ p ∈ T.anti g, (T.sgn p.1 p.2 * γ.coeff p.2) • ∑ q ∈ Φ.src p.1, Φ.ker q p.1 • v q else 0
  have hτ' : ∀ g i, b.repr (τ' g) i = (y₂ i).coeff g := fun g i => by
    show b.repr (∑ i, (y₂ i).coeff g • b i) i = _
    rw [b.repr_sum_self]
  have hv'co : ∀ g, g ∈ T.K ∧ T.good g → ∀ k, (v' g).coeff k =
      ∑ p ∈ T.anti g, (T.sgn p.1 p.2 * γ.coeff p.2) •
        ∑ q ∈ Φ.src p.1, Φ.ker q p.1 • (v q).coeff k := by
    intro g hg k
    show (if g ∈ T.K ∧ T.good g then _ else (0 : H[X])).coeff k = _
    rw [ite_eq_left hg, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Polynomial.coeff_smul, Polynomial.finsetSum_coeff]
    congr 1
  have hgood2 : ∀ g, T.good g → ∀ p ∈ T.anti g, (p.1 ∈ T.K ∧ T.good p.1) ∧ p.2 ∈ T.K ∧
      p.1 + p.2 = g := fun g hg p hp => by
    obtain ⟨h1, h2, h3⟩ := (T.mem_anti _ _).mp hp
    exact ⟨⟨h1, T.good_left _ _ (h3.symm ▸ hg)⟩, h2, h3⟩
  have hv' : ∀ g, g ∈ T.K ∧ T.good g → ∀ k t, b.repr ((v' g).coeff k) t = (w' k t).coeff g := by
    intro g hg k t
    rw [hv'co g hg k, TwistSeries.coeff_mul _ _ hg, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Φ.hom_coeff _ (hgood2 g hg.2 p hp).1, map_smul, map_sum, Finsupp.smul_apply,
      Finsupp.finsetSum_apply, smul_eq_mul, mul_assoc, mul_comm (γ.coeff p.2), ← mul_assoc]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, hw]
  have hFP : FactorPair T Hc wt c τ' v' := by
    refine ⟨fun g => ?_, fun g k => ?_, fun g hg => ?_, fun g hg => ite_eq_right hg, ?_, ?_⟩
    · refine Submodule.sum_mem _ fun i _ => ?_
      by_cases h0 : (y₂ i).coeff g = 0
      · rw [h0, zero_smul]
        exact zero_mem _
      · have h1 := hy₂w i g h0
        have h2 := h.b_mem i
        rw [show deg i = 2 - wt g by omega] at h2
        exact Submodule.smul_mem _ _ h2
    · by_cases hg : g ∈ T.K ∧ T.good g
      swap
      · rw [show v' g = 0 from ite_eq_right hg, coeff_zero]
        exact zero_mem _
      rw [hv'co g hg k]
      refine Submodule.sum_mem _ fun p hp' => ?_
      by_cases h0 : γ.coeff p.2 = 0
      · rw [h0, mul_zero, zero_smul]
        exact zero_mem _
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun q _ => ?_)
      by_cases hk : Φ.ker q p.1 = 0
      · rw [hk, zero_smul]
        exact zero_mem _
      by_cases hq : q ∈ T.K ∧ T.good q
      swap
      · rw [hp.v_supp q hq, coeff_zero, smul_zero]
        exact zero_mem _
      have h1 := hp.v_mem q k
      have h2 : wt q = wt g := by
        rw [hΦwt q p.1 hq.1 hk, ← (hgood2 g hg.2 p hp').2.2, map_add, hγw _ h0, add_zero]
      rw [h2] at h1
      exact Submodule.smul_mem _ _ h1
    · refine Finset.sum_eq_zero fun i _ => ?_
      rw [TwistSeries.coeff_eq_zero _ g hg, zero_smul]
    · refine Finset.sum_eq_zero fun i _ => ?_
      by_contra h0
      have h1 : (y₂ i).coeff 0 ≠ 0 := fun h1 => h0 (by rw [h1, zero_smul])
      have h2 := ((hfin₁.update_add r ηr hηr).update_add u ηu hηu).pos_x i 0 h1
      rw [map_zero] at h2
      exact absurd h2 (lt_irrefl _)
    · have h00 : (0 : G) ∈ T.K ∧ T.good 0 := ⟨T.K.zero_mem, T.good_zero⟩
      have hzero : ∀ p ∈ T.K, rk p ≤ 0 → p = 0 := fun p hpK hle => by
        by_contra h1
        exact absurd (h.rk_pos p hpK h1) (not_lt.mpr hle)
      show (if (0 : G) ∈ T.K ∧ T.good 0 then _ else (0 : H[X])) = _
      rw [ite_eq_left h00, Finset.sum_eq_single (0, 0)]
      · dsimp only
        rw [T.sgn_zero_left, hγ0, one_mul, one_smul, Finset.sum_eq_single 0]
        · rw [Φ.ker_zero 0 h00.1 h00.2, ite_eq_left rfl, one_smul, hp.v_zero]
        · intro q _ hq
          by_cases hk : Φ.ker q 0 = 0
          · rw [hk, zero_smul]
          by_cases hqK : q ∈ T.K ∧ T.good q
          · refine absurd (hzero q hqK.1 ?_) hq
            have := hΦrk q 0 hqK.1 hk
            rwa [map_zero] at this
          · rw [hp.v_supp q hqK, smul_zero]
        · intro hn
          refine absurd (Φ.mem_src 0 0 h00.1 h00.2 h00.1 h00.2 ?_) hn
          rw [Φ.ker_zero 0 h00.1 h00.2, ite_eq_left rfl]
          exact one_ne_zero
      · intro p hp' hne
        obtain ⟨h1, h2, h3⟩ := (T.mem_anti _ _).mp hp'
        have h4 := congrArg rk h3
        rw [map_add, map_zero] at h4
        have h5 := h.rk_nonneg _ h1
        have h6 := h.rk_nonneg _ h2
        exact absurd (Prod.ext (hzero _ h1 (by omega)) (hzero _ h2 (by omega))) hne
      · exact fun hn => absurd ((T.mem_anti _ _).mpr ⟨h00.1, h00.1, add_zero _⟩) hn
  refine ⟨τ', v', hFP, fun g hgK hgg z M hM => ?_⟩
  have hg : g ∈ T.K ∧ T.good g := ⟨hgK, hgg⟩
  -- the value of the new pair in terms of its coordinates
  have e1 : familyValue T E S b τ' v' g z = twistValue E S y₂ w' z g := by
    rw [familyValue_def]
    congr 1
    · refine funext fun i => TwistSeries.ext_of_mem fun q h1 h2 => ?_
      rw [TwistSeries.ofFun_coeff, ite_eq_left ⟨h1, h2⟩, hτ']
    · refine funext fun k => funext fun t => TwistSeries.ext_of_mem fun q h1 h2 => ?_
      rw [TwistSeries.ofFun_coeff, ite_eq_left ⟨h1, h2⟩, hv' q ⟨h1, h2⟩]
  have hfE : TwistFinite rk E y (fun k t => Φ.hom (w k t)) :=
    ⟨hfin.nonneg, hfin.finite_E, hfin₁.pos_x, hfin₁.bound_w⟩
  -- the string shift
  have e2 := twistValue_update_add ((hfE.update_add r ηr hηr).mul_right γ) S u hcu ηu hηuc hηu
    (fun _ => 0) LinearMap.id (fun t d P j => by rw [hSu, zero_smul, zero_add]; rfl) (E' := E)
    (fun d g => by
      rw [finsum_eq_single _ 0 fun i hi => by rw [zero_pow hi, mul_zero, zero_mul], pow_zero,
        pow_zero, mul_one, mul_one, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul]) z g M hM
  rw [e1]
  refine e2.trans (Finset.sum_congr rfl fun j _ => congrArg _ ?_)
  rw [show (LinearMap.id : H →ₗ[ℂ] H) ^ j = LinearMap.id from one_pow j, LinearMap.id_apply]
  -- the divisor shift
  have e3 := twistValue_update_add ((hfE.mul_right γ).mul_right (ηu ^ j)) S r hcr ηr hηrc hηr
    δ N hSr (E' := fun d => Φ.hom (E d)) hE (z + j) g M hM
  refine e3.trans (Finset.sum_congr rfl fun i _ => congrArg _ (congrArg _ ?_))
  -- the scalar factor and the change of exponents
  have hcen : ∀ s : TwistSeries T, s * (γ * ηu ^ j * ηr ^ i) = γ * ηu ^ j * ηr ^ i * s := by
    intro s
    have h1 : Commute s γ := hγc s
    have h2 : Commute s ηu := hηuc s
    have h3 : Commute s ηr := hηrc s
    exact (h1.mul_right (h2.pow_right j)).mul_right (h3.pow_right i)
  have e4 := twistValue_mul_right hfin₁ S (γ * ηu ^ j * ηr ^ i) hcen (z + j + i) hg
  simp only [mul_assoc] at e4 ⊢
  refine e4.trans (Finset.sum_congr rfl fun p hp' => congrArg _ ?_)
  rw [twistValue_push Φ hfin S _ (hgood2 g hgg p hp').1]
  exact Finset.sum_congr rfl fun q _ => by rw [familyValue_def]

end

end HodgeAtoms
