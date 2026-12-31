module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_ring
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_value
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.exponent_cone
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_data
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_degree
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.gaussian_moments
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.glue.setup
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.variable_change
public import HodgeAtoms.Nodes.«def».iritani.master_center_normal_first_chern
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.heat_match
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.Algebra.Polynomial.Laurent.Basic
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.pair_push
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.heat_bounds
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.heat_extension
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Ring

public noncomputable section

open scoped Classical
open PowerSeries

namespace HodgeAtoms

/-- Steps 4–5 of the finite heat evolution: apply `exists_factorPair_heatFlow` on `heatCone D s ε`,
specialize `s ↦ 0` and `ε ↦ (2(1-r)ω)⁻¹ · (0, 1)` back to `glueCone D U`, and identify the
resulting `familyValue` with the finite Gaussian moment formula. -/
theorem heat_specialize_step
    {N_grp B U' H : Type} [AddCommGroup N_grp] [LinearOrder B] [LinearOrder U']
    [Ring H] [Algebra ℂ H]
    (D : AddSubmonoid N_grp) (am : N_grp →+ ℤ)
    (ham : ∀ d ∈ D, d ≠ 0 → 0 < am d)
    (U : Finset B)
    (weight lambdaPower : B → ℤ)
    (s ε : U') (hsε : s ≠ ε) (ι : ↥U ↪o U')
    (hs_not_range : s ∉ Set.range ι) (hε_not_range : ε ∉ Set.range ι)
    (hrange_U' : ∀ a : U', a ∉ Set.range ι → a = s ∨ a = ε)
    (θ' : U' → ℤ) (hθ'_ι : ∀ u : ↥U, θ' (ι u) = weight u.1)
    (hθ'_s : θ' s = 0) (hθ'_ε : θ' ε = -2)
    (hA₀ : ∀ x ∈ glueCone D U, {fs : List ((N_grp × ℤ) × (↥U →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ glueCone D U ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (hA' : ∀ x ∈ heatCone D s ε, {fs : List ((N_grp × ℤ) × (U' →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ heatCone D s ε ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (ν ρHom : N_grp →+ ℤ)
    (wtL : (N_grp × ℤ) →+ ℤ) (hwtL_apply : ∀ l : N_grp × ℤ, wtL l = ν l.1 - 2 * l.2)
    (wt' : ((N_grp × ℤ) × (U' →₀ ℕ)) →+ ℤ)
    (hwt'_apply : ∀ (l : N_grp × ℤ) (m : U' →₀ ℕ),
      wt' (l, m) = wtL l + m.sum (fun a e => (e : ℤ) * θ' a))
    {N_b : ℕ} (b : Module.Basis (Fin N_b) ℂ H) (deg : Fin N_b → ℕ)
    (Hc : ℤ → Submodule ℂ H) (hone : (1 : H) ∈ Hc 0)
    (S : Fin N_b → ↥D × (Fin N_b →₀ ℕ) → ℕ → H) (wD : ↥D → ℤ)
    (ρ_C : H) (hρ_comm : ∀ x : H, Commute x ρ_C)
    (r : ℕ) (hr : 2 ≤ r) (ω : ℂ) (hω : ω ≠ 0) (χ : ↥D → ℂ)
    (N_op : H →ₗ[ℂ] H) (ηr_coeff : ℂ)
    (hN_pow : ∀ (i : ℕ) (x : H), (ηr_coeff ^ i) • ((N_op ^ i) x) = ((-1 : ℂ) ^ i) • (ρ_C ^ i * x))
    (hSD' : SolutionData (familyTwist θ' (heatCone D s ε) hA')
      Hc wt' (heatRank am ε)
      (novikovSeries θ' (heatCone D s ε) hA' (fun d : ↥D => (d.val, (0 : ℤ))) χ)
      S b (fun i => (deg i : ℤ)) wD)
    (hder : ∀ τ v, FactorPair (familyTwist θ' (heatCone D s ε) hA') Hc wt' 1 τ v →
      ∃ r_poly : (N_grp × ℤ) × (U' →₀ ℕ) → Polynomial H,
        (∀ g, ¬ (g ∈ (familyTwist θ' (heatCone D s ε) hA').K ∧
          (familyTwist θ' (heatCone D s ε) hA').good g) → r_poly g = 0) ∧
        ∀ g z, familyValue (familyTwist θ' (heatCone D s ε) hA')
          (novikovSeries θ' (heatCone D s ε) hA' (fun d : ↥D => (d.val, (0 : ℤ))) χ)
          S b τ r_poly (g + ((((0 : N_grp), (1 : ℤ)) + ((0 : N_grp), (1 : ℤ))), 0)) z =
          ((g.2 ε : ℂ) + 1) • familyValue (familyTwist θ' (heatCone D s ε) hA')
            (novikovSeries θ' (heatCone D s ε) hA' (fun d : ↥D => (d.val, (0 : ℤ))) χ)
            S b τ v (g + (0, Finsupp.single ε 1)) (z - 1) -
            (((g.2 s : ℂ) + 1) * ((g.2 s : ℂ) + 2)) •
              familyValue (familyTwist θ' (heatCone D s ε) hA')
                (novikovSeries θ' (heatCone D s ε) hA' (fun d : ↥D => (d.val, (0 : ℤ))) χ)
                S b τ v (g + (0, Finsupp.single s 1) + (0, Finsupp.single s 1)) (z - 2))
    (y : ↥D → (↥U →₀ ℕ) → ℤ → LaurentPolynomial H)
    (hy_rep : ∀ (d : ↥D) (m : ↥U →₀ ℕ), (∃ u : ↥U, Odd (weight u.1) ∧ 1 < m u) →
      ∀ (L : ℤ), y d m L = 0)
    (τ₂ : (N_grp × ℤ) × (U' →₀ ℕ) → H)
    (v₂ : (N_grp × ℤ) × (U' →₀ ℕ) → Polynomial H)
    (hFP₂ : FactorPair (familyTwist θ' (heatCone D s ε) hA') Hc wt' 1 τ₂ v₂)
    (hMV₂ : ∀ (d : ↥D) (n_q : ℤ) (m : ↥U →₀ ℕ) (A_s : ℕ),
      (∀ u : ↥U, Odd (weight u.1) → m u ≤ 1) →
      ((d.val, n_q), m.embDomain ι.toEmbedding + Finsupp.single s A_s) ∈ heatCone D s ε →
      ∀ (z_arg : ℤ) (M : ℕ),
      heatRank am ε ((d.val, n_q), m.embDomain ι.toEmbedding + Finsupp.single s A_s) < M →
      familyValue (familyTwist θ' (heatCone D s ε) hA')
        (novikovSeries θ' (heatCone D s ε) hA' (fun d : ↥D => (d.val, (0 : ℤ))) χ)
        S b τ₂ v₂
        ((d.val, n_q), m.embDomain ι.toEmbedding + Finsupp.single s A_s) z_arg =
      ∑ j_idx ∈ Finset.range M, (j_idx.factorial : ℂ)⁻¹ •
      ∑ i_idx ∈ Finset.range M, (i_idx.factorial : ℂ)⁻¹ •
      (N_op ^ i_idx) (
        if 0 ≤ n_q + (j_idx : ℤ) then
          let L : ℤ := n_q + (j_idx : ℤ)
          let k : ℤ := (ρHom d.val - m.sum (fun u n => (n : ℤ) * lambdaPower u.1)) + L
          (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal A_s,
            PowerSeries.coeff ab.2
              (PowerSeries.rescale (1 - ((r + 1 : ℕ) : ℂ) / 2) (PowerSeries.exp ℂ) *
               (PowerSeries.C (-((1 - (r : ℂ)) * ω)) * stationaryPhase ℂ) ^ j_idx *
               (PowerSeries.C ηr_coeff * PowerSeries.X) ^ i_idx) *
            ((-(k : ℂ)) ^ ab.1 * (ab.1.factorial : ℂ)⁻¹)) •
          (ω ^ (-k) • (y d m L).coeff (z_arg + (j_idx : ℤ) + (i_idx : ℤ)))
        else 0)) :
    ∃ (τ₄ : (N_grp × ℤ) × (↥U →₀ ℕ) → H) (v₄ : (N_grp × ℤ) × (↥U →₀ ℕ) → Polynomial H),
      FactorPair (familyTwist (fun u : ↥U => weight u.1) (glueCone D U) hA₀)
        Hc (glueWeight ν weight U) 1 τ₄ v₄ ∧
      ∀ (d : ↥D) (n : ℤ) (m : ↥U →₀ ℕ) (p : ℤ),
        familyValue (familyTwist (fun u : ↥U => weight u.1) (glueCone D U) hA₀)
          (novikovSeries (fun u : ↥U => weight u.1) (glueCone D U) hA₀
            (fun d : ↥D => (d.val, (0 : ℤ))) χ)
          S b τ₄ v₄ ((d.val, n), m) p =
        (abstractGaussianMoment ρ_C hρ_comm r ω
          (ρHom d.val - m.sum (fun u n => (n : ℤ) * lambdaPower u.1)) n (y d m)).coeff p := by
  let θ_U : ↥U → ℤ := fun u => weight u.1
  let A₀ := glueCone D U
  let A' := heatCone D s ε
  let rk' := heatRank am ε
  let E_χ' := novikovSeries θ' A' hA' (fun d : ↥D => (d.val, (0 : ℤ))) χ
  let E_χ := novikovSeries θ_U A₀ hA₀ (fun d : ↥D => (d.val, (0 : ℤ))) χ
  let scale : ℂ := (1 - (r : ℂ)) * ω
  let c_γ : ℂ := 1 - ((r + 1 : ℕ) : ℂ) / 2
  have hs_even : ¬ Odd (θ' s) := by rw [hθ'_s]; decide
  have hε_even : ¬ Odd (θ' ε) := by rw [hθ'_ε]; decide
  have heven_not_range : ∀ a : U', a ∉ Set.range ι → ¬ Odd (θ' a) := fun a ha => by
    rcases hrange_U' a ha with rfl | rfl
    · exact hs_even
    · exact hε_even
  obtain ⟨hfoldA, -, -, hrk_lt, hslice⟩ := heatCone_flow_bounds D am s ε hsε
  have hwt_s : wt' (0, Finsupp.single s 1) = 0 := by
    rw [hwt'_apply, map_zero, zero_add, Finsupp.sum_single_index (by simp), hθ'_s, mul_zero]
  have hwt_ε : wt' (0, Finsupp.single ε 1) = -2 := by
    rw [hwt'_apply, map_zero, zero_add, Finsupp.sum_single_index (by simp), hθ'_ε, Nat.cast_one,
      one_mul]
  have hE_ε : ∀ d g, (E_χ' d).coeff g ≠ 0 → g.2 ε = 0 := by
    intro d g hg
    have h1 := novikovSeries_coeff_ne_zero θ' A' hA' (fun d : ↥D => (d.val, (0 : ℤ))) χ d g hg
    rw [h1]
    rfl
  obtain ⟨τ₃, v₃, hFP₃, hMV₃⟩ := exists_factorPair_heatFlow hSD' 1 one_ne_zero hone s ε hsε
    hs_even hε_even hwt_s hwt_ε hrk_lt hE_ε (fun g h => (hfoldA g).mp h)
    (((0 : N_grp), (1 : ℤ)) + ((0 : N_grp), (1 : ℤ))) hder hFP₂
  let a₀ : ℂ := (2 * scale)⁻¹
  let Φ_spec := specializeKernel (hA := hA₀) ι θ_U θ' hθ'_ι heven_not_range s ε hrange_U'
    hε_not_range (0, 1) a₀ A' hA'
    (fun l m hm ms => by
      have h1 := (hslice l m hm ms).1
      rw [glueCone_mem]
      refine ⟨by simpa using ((mem_heatCone D s ε (l, m)).mp hm).1, ?_⟩
      change 0 ≤ l.2 + (m ε : ℕ) • (1 : ℤ)
      simpa using h1)
    (fun g => (3 * g.1.2).toNat)
    (fun l m hm ms => by
      have h2 := (hslice l m hm ms).2
      simpa using h2)
  have hwt_spec : ∀ p q, p ∈ (familyTwist θ' A' hA').K → Φ_spec.ker p q ≠ 0 →
      wt' p = glueWeight ν weight U q := by
    intro p q _ hne
    rw [specializeKernel_ker] at hne
    have hq : (p.1 + p.2 ε • (0, 1), restrictBulk ι p.2) = q := by
      by_contra h; exact hne (ite_eq_right h)
    rw [ite_eq_left hq] at hne
    have hs0 : p.2 s = 0 := by
      by_contra h; exact hne (by rw [zero_pow h, zero_mul])
    rw [← hq, hwt'_apply, hwtL_apply, glueWeight_apply]
    have hsum : p.2.sum (fun a n => (n : ℤ) * θ' a) =
        (restrictBulk ι p.2).sum (fun u n => (n : ℤ) * weight u.1) - 2 * (p.2 ε : ℤ) := by
      have hsplit : p.2 = (restrictBulk ι p.2).embDomain ι.toEmbedding + Finsupp.single ε (p.2 ε) := by
        refine Finsupp.ext fun a => ?_
        rw [Finsupp.add_apply]
        by_cases ha : a ∈ Set.range ι
        · obtain ⟨u, rfl⟩ := ha
          rw [Finsupp.single_eq_of_ne (fun h => hε_not_range ⟨u, h⟩), add_zero]
          exact ((Finsupp.embDomain_apply_self ι.toEmbedding _ u).trans
            (restrictBulk_apply ι p.2 u)).symm
        · rw [Finsupp.embDomain_of_notMem_range _ _ _ ha, zero_add]
          rcases hrange_U' a ha with rfl | rfl
          · rw [Finsupp.single_eq_of_ne hsε, hs0]
          · rw [Finsupp.single_eq_same]
      conv_lhs => rw [hsplit]
      rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring),
        Finsupp.embDomain_eq_mapDomain, Finsupp.sum_mapDomain_index_inj ι.toEmbedding.injective,
        Finsupp.sum_single_index (by simp), hθ'_ε]
      have hcongr : (restrictBulk ι p.2).sum (fun u n => (n : ℤ) * θ' (ι u)) =
          (restrictBulk ι p.2).sum (fun u n => (n : ℤ) * weight u.1) :=
        Finsupp.sum_congr fun u _ => by rw [hθ'_ι u]
      rw [show (restrictBulk ι p.2).sum (fun a b => (b : ℤ) * θ' (ι.toEmbedding a)) =
          (restrictBulk ι p.2).sum (fun u n => (n : ℤ) * weight u.1) from hcongr]
      ring
    rw [hsum]
    dsimp only
    rw [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero,
      nsmul_eq_mul, mul_one]
    ring
  have hzero_spec : ∀ p, p ∈ (familyTwist θ' A' hA').K → Φ_spec.ker p 0 ≠ 0 → p = 0 := by
    intro p hp hne
    rw [specializeKernel_ker] at hne
    have hq : (p.1 + p.2 ε • (0, 1), restrictBulk ι p.2) = 0 := by
      by_contra h; exact hne (ite_eq_right h)
    rw [ite_eq_left hq] at hne
    have hs0 : p.2 s = 0 := by
      by_contra h; exact hne (by rw [zero_pow h, zero_mul])
    have hp1_1 : p.1.1 = 0 := by
      have := congrArg (fun x : (N_grp × ℤ) × (↥U →₀ ℕ) => x.1.1) hq
      simpa using this
    have hp1_2 : p.1.2 + (p.2 ε : ℤ) = 0 := by
      have := congrArg (fun x : (N_grp × ℤ) × (↥U →₀ ℕ) => x.1.2) hq
      simpa using this
    have hrb0 : restrictBulk ι p.2 = 0 := congrArg Prod.snd hq
    have hle := ((mem_heatCone D s ε p).mp ((familyTwist_mem_K θ' A' hA' p).mp hp)).2
    have hε0 : p.2 ε = 0 := by omega
    refine Prod.ext (Prod.ext hp1_1 (by change p.1.2 = 0; omega)) (Finsupp.ext fun a => ?_)
    by_cases ha : a ∈ Set.range ι
    · obtain ⟨u, rfl⟩ := ha
      exact (restrictBulk_apply ι p.2 u).symm.trans (DFunLike.congr_fun hrb0 u)
    · rcases hrange_U' a ha with rfl | rfl
      · exact hs0
      · exact hε0
  have hE_spec : ∀ d : ↥D, Φ_spec.hom (E_χ' d) = E_χ d := by
    intro d
    refine TwistSeries.ext_of_mem fun q hqK hqg => ?_
    rw [Φ_spec.hom_coeff (E_χ' d) ⟨hqK, hqg⟩]
    dsimp only [E_χ]
    rw [novikovSeries_def, familySeries_coeff, ite_eq_left ⟨hqK, hqg⟩]
    by_cases hq : q = ((d.val, 0), 0)
    · subst hq
      rw [ite_eq_left rfl]
      have h0mem : ((d.val, (0 : ℤ)), (0 : U' →₀ ℕ)) ∈ Φ_spec.src ((d.val, 0), 0) :=
        Φ_spec.mem_src ((d.val, 0), 0) ((d.val, 0), 0)
          ((familyTwist_mem_K θ' A' hA' _).mpr ((mem_heatCone D s ε _).mpr ⟨d.2, by simp⟩))
          ((familyTwist_good θ' A' hA' _).mpr fun _ _ => Nat.zero_le _)
          hqK hqg (by
            rw [specializeKernel_ker]
            have h1 : (((d.val, (0 : ℤ)) + (0 : U' →₀ ℕ) ε • (0, 1), restrictBulk ι (0 : U' →₀ ℕ)) :
                (N_grp × ℤ) × (↥U →₀ ℕ)) = ((d.val, 0), 0) := by simp [map_zero]
            rw [ite_eq_left h1]
            simp)
      rw [Finset.sum_eq_single ((d.val, (0 : ℤ)), (0 : U' →₀ ℕ))]
      · dsimp only [E_χ']
        rw [specializeKernel_ker, novikovSeries_def, familySeries_coeff]
        have h1 : (((d.val, (0 : ℤ)) + (0 : U' →₀ ℕ) ε • (0, 1), restrictBulk ι (0 : U' →₀ ℕ)) :
            (N_grp × ℤ) × (↥U →₀ ℕ)) = ((d.val, 0), 0) := by
          simp [map_zero]
        have h0Kg : ((d.val, (0 : ℤ)), (0 : U' →₀ ℕ)) ∈ (familyTwist θ' A' hA').K ∧
            (familyTwist θ' A' hA').good ((d.val, 0), 0) :=
          ⟨(familyTwist_mem_K θ' A' hA' _).mpr ((mem_heatCone D s ε _).mpr ⟨d.2, by simp⟩),
            (familyTwist_good θ' A' hA' _).mpr fun _ _ => Nat.zero_le _⟩
        rw [ite_eq_left h1, ite_eq_left h0Kg, ite_eq_left rfl]
        simp
      · intro p _ hp
        have hz : (E_χ' d).coeff p = 0 := by
          by_contra hne
          exact hp (novikovSeries_coeff_ne_zero θ' A' hA' _ χ d p hne)
        rw [hz, mul_zero]
      · exact fun h => absurd h0mem h
    · rw [ite_eq_right hq]
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases hp : p = ((d.val, 0), 0)
      · subst hp
        rw [specializeKernel_ker]
        have hne : (((d.val, (0 : ℤ)) + (0 : U' →₀ ℕ) ε • (0, 1), restrictBulk ι (0 : U' →₀ ℕ)) :
            (N_grp × ℤ) × (↥U →₀ ℕ)) ≠ q := by
          simpa [map_zero] using Ne.symm hq
        rw [ite_eq_right hne, zero_mul]
      · have hz : (E_χ' d).coeff p = 0 := by
          by_contra hne
          exact hp (novikovSeries_coeff_ne_zero θ' A' hA' _ χ d p hne)
        rw [hz, mul_zero]
  obtain ⟨τ₄, v₄, hFP₄, hMV₄_raw⟩ := FactorPair.push hSD' Φ_spec hwt_spec hzero_spec hE_spec hFP₃
  refine ⟨τ₄, v₄, hFP₄, fun d n m p => ?_⟩
  rw [abstractGaussianMoment_def]
  dsimp only
  by_cases hn : n < 0
  · rw [ite_eq_left hn, familyValue_eq_zero E_χ S b τ₄ v₄ _ (fun h => by
      have hge : 0 ≤ n := ((glueCone_mem D U _).mp ((familyTwist_mem_K θ_U A₀ hA₀ _).mp h.1)).2
      omega) p]
    simp
  by_cases hmgood : ∀ u, Odd (θ_U u) → m u ≤ 1
  swap
  · push Not at hmgood
    obtain ⟨u, hu, hlt⟩ := hmgood
    rw [familyValue_eq_zero E_χ S b τ₄ v₄ _
        (fun h => absurd (((familyTwist_good θ_U A₀ hA₀ _).mp h.2) u hu) (not_le.mpr hlt)) p,
      ite_eq_right hn]
    have hy0 : ∀ l : ℕ, y d m l = 0 := fun l => hy_rep d m ⟨u, hu, hlt⟩ l
    simp [hy0]
  have hn_nonneg : 0 ≤ n := not_lt.mp hn
  set nNat : ℕ := n.toNat with hnNat_def
  have hn_cast : (nNat : ℤ) = n := Int.toNat_of_nonneg hn_nonneg
  have hqK : ((d.val, n), m) ∈ A₀ := (glueCone_mem D U _).mpr ⟨d.2, hn_nonneg⟩
  rw [hMV₄_raw ((d.val, n), m) ((familyTwist_mem_K θ_U A₀ hA₀ _).mpr hqK)
    ((familyTwist_good θ_U A₀ hA₀ _).mpr hmgood) p, ite_eq_right hn]
  let embSpec : ℕ → (N_grp × ℤ) × (U' →₀ ℕ) := fun b_idx =>
    ((d.val, n - b_idx), m.embDomain ι.toEmbedding + Finsupp.single ε b_idx)
  have hinjSpec : Function.Injective embSpec := by
    intro b₁ b₂ h
    have h2 := congrArg (fun x : (N_grp × ℤ) × (U' →₀ ℕ) => x.2 ε) h
    dsimp only [embSpec] at h2
    rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.embDomain_of_notMem_range _ _ _ hε_not_range,
      Finsupp.single_eq_same, Finsupp.single_eq_same, zero_add, zero_add] at h2
    exact h2
  have hsum_spec :
      (∑ q ∈ Φ_spec.src ((d.val, n), m),
        Φ_spec.ker q ((d.val, n), m) •
          familyValue (familyTwist θ' A' hA') E_χ' S b τ₃ v₃ q p) =
      ∑ b_idx ∈ Finset.range (3 * nNat + 1),
        Φ_spec.ker (embSpec b_idx) ((d.val, n), m) •
          familyValue (familyTwist θ' A' hA') E_χ' S b τ₃ v₃ (embSpec b_idx) p := by
    rw [← Finset.sum_image (f := fun q => Φ_spec.ker q ((d.val, n), m) •
      familyValue (familyTwist θ' A' hA') E_χ' S b τ₃ v₃ q p) (fun _ _ _ _ h => hinjSpec h)]
    have hsub1 : (∑ q ∈ Φ_spec.src ((d.val, n), m) ∩ (Finset.range (3 * nNat + 1)).image embSpec,
        Φ_spec.ker q ((d.val, n), m) •
          familyValue (familyTwist θ' A' hA') E_χ' S b τ₃ v₃ q p) =
        ∑ q ∈ Φ_spec.src ((d.val, n), m),
          Φ_spec.ker q ((d.val, n), m) •
            familyValue (familyTwist θ' A' hA') E_χ' S b τ₃ v₃ q p := by
      refine Finset.sum_subset Finset.inter_subset_left fun q hq hnot => ?_
      by_contra hne
      apply hnot
      refine Finset.mem_inter.mpr ⟨hq, ?_⟩
      have hker_ne : Φ_spec.ker q ((d.val, n), m) ≠ 0 := fun h0 => hne (by rw [h0, zero_smul])
      have hqK' : q ∈ A' := by
        by_contra hnotK
        have hfv0 : familyValue (familyTwist θ' A' hA') E_χ' S b τ₃ v₃ q p = 0 :=
          familyValue_eq_zero E_χ' S b τ₃ v₃ q
            (fun h => hnotK ((familyTwist_mem_K θ' A' hA' q).mp h.1)) p
        exact hne (by rw [hfv0, smul_zero])
      rw [specializeKernel_ker] at hker_ne
      have heq : (q.1 + q.2 ε • (0, 1), restrictBulk ι q.2) = ((d.val, n), m) := by
        by_contra h; exact hker_ne (ite_eq_right h)
      rw [ite_eq_left heq] at hker_ne
      have hqs0 : q.2 s = 0 := by
        by_contra h; exact hker_ne (by rw [zero_pow h, zero_mul])
      have hq1_1 : q.1.1 = d.val := by
        have := congrArg (fun x : (N_grp × ℤ) × (↥U →₀ ℕ) => x.1.1) heq
        simpa using this
      have hq1_2 : q.1.2 + (q.2 ε : ℤ) = n := by
        have := congrArg (fun x : (N_grp × ℤ) × (↥U →₀ ℕ) => x.1.2) heq
        simpa using this
      have hq_rb : restrictBulk ι q.2 = m := congrArg Prod.snd heq
      have hle := ((mem_heatCone D s ε q).mp hqK').2
      refine Finset.mem_image.mpr ⟨q.2 ε, Finset.mem_range.mpr (by omega), ?_⟩
      refine Prod.ext (Prod.ext hq1_1.symm (by dsimp only [embSpec]; omega)) (Finsupp.ext fun a => ?_)
      rw [Finsupp.add_apply]
      by_cases ha : a ∈ Set.range ι
      · obtain ⟨u, rfl⟩ := ha
        rw [Finsupp.single_eq_of_ne (fun h => hε_not_range ⟨u, h⟩), add_zero]
        exact (Finsupp.embDomain_apply_self ι.toEmbedding m u).trans
          ((DFunLike.congr_fun hq_rb u).symm.trans (restrictBulk_apply ι q.2 u))
      · rw [Finsupp.embDomain_of_notMem_range _ _ _ ha, zero_add]
        rcases hrange_U' a ha with rfl | rfl
        · rw [Finsupp.single_eq_of_ne hsε, hqs0]
        · rw [Finsupp.single_eq_same]
    have hsub2 : (∑ q ∈ Φ_spec.src ((d.val, n), m) ∩ (Finset.range (3 * nNat + 1)).image embSpec,
        Φ_spec.ker q ((d.val, n), m) •
          familyValue (familyTwist θ' A' hA') E_χ' S b τ₃ v₃ q p) =
        ∑ q ∈ (Finset.range (3 * nNat + 1)).image embSpec,
          Φ_spec.ker q ((d.val, n), m) •
            familyValue (familyTwist θ' A' hA') E_χ' S b τ₃ v₃ q p := by
      refine Finset.sum_subset Finset.inter_subset_right fun q hq hnot => ?_
      by_contra hne
      apply hnot
      refine Finset.mem_inter.mpr ⟨?_, hq⟩
      have hker_ne : Φ_spec.ker q ((d.val, n), m) ≠ 0 := fun h0 => hne (by rw [h0, zero_smul])
      have hqKg : q ∈ (familyTwist θ' A' hA').K ∧ (familyTwist θ' A' hA').good q := by
        by_contra hnotKg
        exact hne (by rw [familyValue_eq_zero E_χ' S b τ₃ v₃ q hnotKg p, smul_zero])
      exact Φ_spec.mem_src q ((d.val, n), m) hqKg.1 hqKg.2
        ((familyTwist_mem_K θ_U A₀ hA₀ _).mpr hqK)
        ((familyTwist_good θ_U A₀ hA₀ _).mpr hmgood) hker_ne
    exact hsub1.symm.trans hsub2
  rw [hsum_spec]
  have ham_nn : 0 ≤ am d.val := by
    by_cases h0 : d.val = 0
    · rw [h0, map_zero]
    · exact (ham d.val d.2 h0).le
  let M : ℕ := max (6 * nNat + 1) ((am d.val + 2 * n + (m.degree : ℤ)).toNat + 1)
  have hM_6n : 6 * nNat + 1 ≤ M := le_max_left _ _
  have hsum_match :
      (∑ b_idx ∈ Finset.range (3 * nNat + 1),
        Φ_spec.ker (embSpec b_idx) ((d.val, n), m) •
          familyValue (familyTwist θ' A' hA') E_χ' S b τ₃ v₃ (embSpec b_idx) p) =
      ∑ b_idx ∈ Finset.range (3 * nNat + 1),
        (((2 * scale)⁻¹) ^ b_idx * heatCoeff 0 b_idx) •
        ∑ j_idx ∈ Finset.range M, (j_idx.factorial : ℂ)⁻¹ •
        ∑ i_idx ∈ Finset.range M, (i_idx.factorial : ℂ)⁻¹ •
        (N_op ^ i_idx) (
          if 0 ≤ (nNat : ℤ) - (b_idx : ℤ) + (j_idx : ℤ) then
            let L : ℤ := (nNat : ℤ) - (b_idx : ℤ) + (j_idx : ℤ)
            let k : ℤ := (ρHom d.val - m.sum (fun u n => (n : ℤ) * lambdaPower u.1)) + L
            (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal (2 * b_idx),
              PowerSeries.coeff ab.2
                (PowerSeries.rescale c_γ (PowerSeries.exp ℂ) *
                 (PowerSeries.C (-scale) * stationaryPhase ℂ) ^ j_idx *
                 (PowerSeries.C ηr_coeff * PowerSeries.X) ^ i_idx) *
              ((-(k : ℂ)) ^ ab.1 * (ab.1.factorial : ℂ)⁻¹)) •
            (ω ^ (-k) • (y d m L).coeff (p - (b_idx : ℤ) + (j_idx : ℤ) + (i_idx : ℤ)))
          else 0) := by
    refine Finset.sum_congr rfl fun b_idx hb => ?_
    have hb_le : b_idx ≤ 3 * nNat := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
    have hbs : (embSpec b_idx).2 s = 0 := by
      dsimp only [embSpec]
      rw [Finsupp.add_apply, Finsupp.embDomain_of_notMem_range _ _ _ hs_not_range,
        Finsupp.single_eq_of_ne hsε, add_zero]
    have hbε : (embSpec b_idx).2 ε = b_idx := by
      dsimp only [embSpec]
      rw [Finsupp.add_apply, Finsupp.embDomain_of_notMem_range _ _ _ hε_not_range,
        Finsupp.single_eq_same, zero_add]
    have hrb : restrictBulk ι (embSpec b_idx).2 = m := by
      dsimp only [embSpec]
      rw [map_add, restrictBulk_embDomain, restrictBulk_single_of_notMem ι ε hε_not_range,
        add_zero]
    have hker : Φ_spec.ker (embSpec b_idx) ((d.val, n), m) = a₀ ^ b_idx := by
      rw [specializeKernel_ker, hbs, hbε, hrb]
      have heq : ((d.val, n - (b_idx : ℤ)) + b_idx • ((0, 1) : N_grp × ℤ), m) = ((d.val, n), m) := by
        refine Prod.ext (Prod.ext (by simp) ?_) rfl
        change n - (b_idx : ℤ) + (b_idx : ℕ) • (1 : ℤ) = n
        simp
      rw [ite_eq_left heq, pow_zero, one_mul]
    have hbgood : ∀ a, Odd (θ' a) → (embSpec b_idx).2 a ≤ 1 := by
      rw [← good_restrict_iff ι θ_U θ' hθ'_ι heven_not_range, hrb]
      exact hmgood
    have hfold_eq : heatFold s ε (embSpec b_idx) =
        ((d.val, n - (b_idx : ℤ)), m.embDomain ι.toEmbedding + Finsupp.single s (2 * b_idx)) := by
      rw [heatFold_def, hbε]
      refine Prod.ext rfl ?_
      dsimp only [embSpec]
      rw [Finsupp.erase_add, Finsupp.erase_single, add_zero,
        Finsupp.erase_of_notMem_support (fun h =>
          (Finsupp.mem_support_iff.mp h) (Finsupp.embDomain_of_notMem_range _ _ _ hε_not_range))]
    have hfold_K : heatFold s ε (embSpec b_idx) ∈ A' := by
      rw [hfold_eq, mem_heatCone]
      refine ⟨d.2, ?_⟩
      change 0 ≤ 3 * (n - (b_idx : ℤ)) +
        ((m.embDomain ι.toEmbedding + Finsupp.single s (2 * b_idx)) s : ℤ) +
        2 * ((m.embDomain ι.toEmbedding + Finsupp.single s (2 * b_idx)) ε : ℤ)
      rw [Finsupp.add_apply, Finsupp.embDomain_of_notMem_range _ _ _ hs_not_range,
        Finsupp.single_eq_same, zero_add, Finsupp.add_apply,
        Finsupp.embDomain_of_notMem_range _ _ _ hε_not_range, Finsupp.single_eq_of_ne hsε.symm, add_zero]
      push_cast
      omega
    have hfold_rk : rk' (heatFold s ε (embSpec b_idx)) < (M : ℤ) := by
      rw [hfold_eq, heatRank_apply]
      have hdeg_add : (m.embDomain ι.toEmbedding + Finsupp.single s (2 * b_idx)).degree =
          m.degree + 2 * b_idx := by
        rw [map_add, Finsupp.degree_single, Finsupp.embDomain_eq_mapDomain,
          Finsupp.degree_mapDomain]
      have hε0 : (m.embDomain ι.toEmbedding + Finsupp.single s (2 * b_idx)) ε = 0 := by
        rw [Finsupp.add_apply, Finsupp.embDomain_of_notMem_range _ _ _ hε_not_range,
          Finsupp.single_eq_of_ne hsε.symm, add_zero]
      change am d.val + 2 * (n - (b_idx : ℤ)) +
        ((m.embDomain ι.toEmbedding + Finsupp.single s (2 * b_idx)).degree : ℕ) +
        2 * ((m.embDomain ι.toEmbedding + Finsupp.single s (2 * b_idx)) ε : ℕ) < (M : ℤ)
      rw [hdeg_add, hε0]
      have hM2 : (am d.val + 2 * n + (m.degree : ℤ)).toNat + 1 ≤ M := le_max_right _ _
      push_cast
      omega
    rw [hker, hMV₃ (embSpec b_idx) p, ite_eq_left hbgood, hbs, hbε, smul_smul, hfold_eq,
      hMV₂ d (n - (b_idx : ℤ)) m (2 * b_idx) hmgood (hfold_eq ▸ hfold_K) (p - (b_idx : ℤ)) M
        (hfold_eq ▸ hfold_rk), hn_cast]
  rw [hsum_match]
  have hmatch := centerGaussianMoment_heat_sum_eq ρ_C hρ_comm r hr ω hω N_op ηr_coeff hN_pow
    (ρHom d.val - m.sum (fun u n => (n : ℤ) * lambdaPower u.1)) nNat (y d m) p M hM_6n
  simpa only [hn_cast, scale, c_γ] using hmatch

end HodgeAtoms
