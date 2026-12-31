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
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.Algebra.Polynomial.Laurent
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.heat_setup
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.heat_match
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.pair_push
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.monomial_kernel
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.flow_kernel
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.flow_monomial
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.flow_solution
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul.api
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Ring

public noncomputable section

open scoped Classical
open PowerSeries

namespace HodgeAtoms

/-- Step 2 of the finite heat evolution: push an ordinary `FactorPair` on `glueCone D U` into
`heatCone D s ε` while rescaling curve and label exponents by the branch phase `ω`. -/
theorem heat_ext_push
    {N_grp B U' H : Type} [AddCommGroup N_grp] [LinearOrder B] [LinearOrder U']
    [Ring H] [Algebra ℂ H]
    (D : AddSubmonoid N_grp) (U : Finset B)
    (weight lambdaPower : B → ℤ)
    (s ε : U') (ι : ↥U ↪o U')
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
    (Hc : ℤ → Submodule ℂ H)
    (rk₀ : ((N_grp × ℤ) × (↥U →₀ ℕ)) →+ ℤ)
    (S : Fin N_b → ↥D × (Fin N_b →₀ ℕ) → ℕ → H) (wD : ↥D → ℤ)
    (ω : ℂ) (hω : ω ≠ 0) (χ : ↥D → ℂ)
    (hχ_eq : ∀ d : ↥D, (-ω) ^ (-ρHom d.val) = χ d)
    (hSD₀ : SolutionData (familyTwist (fun u : ↥U => weight u.1) (glueCone D U) hA₀)
      Hc (glueWeight ν weight U) rk₀
      (novikovSeries (fun u : ↥U => weight u.1) (glueCone D U) hA₀
        (fun d : ↥D => (d.val, (0 : ℤ))) (fun _ => 1))
      S b (fun i => (deg i : ℤ)) wD)
    (y : ↥D → (↥U →₀ ℕ) → ℤ → LaurentPolynomial H)
    (τ₀ : (N_grp × ℤ) × (↥U →₀ ℕ) → H)
    (v₀ : (N_grp × ℤ) × (↥U →₀ ℕ) → Polynomial H)
    (hFP₀ : FactorPair (familyTwist (fun u : ↥U => weight u.1) (glueCone D U) hA₀)
      Hc (glueWeight ν weight U) 1 τ₀ v₀)
    (hMV₀ : ∀ (d : ↥D) (L : ℤ) (m : ↥U →₀ ℕ) (p : ℤ),
      familyValue (familyTwist (fun u : ↥U => weight u.1) (glueCone D U) hA₀)
        (novikovSeries (fun u : ↥U => weight u.1) (glueCone D U) hA₀
          (fun d : ↥D => (d.val, (0 : ℤ))) (fun _ => 1))
        S b τ₀ v₀ ((d.val, L), m) p =
        ((-1 : ℂ) ^ (ρHom d.val)) • (y d m L).coeff p) :
    ∃ (τ₁ : (N_grp × ℤ) × (U' →₀ ℕ) → H) (v₁ : (N_grp × ℤ) × (U' →₀ ℕ) → Polynomial H),
      FactorPair (familyTwist θ' (heatCone D s ε) hA') Hc wt' 1 τ₁ v₁ ∧
      ∀ (d : ↥D) (L : ℤ) (m' : U' →₀ ℕ), ((d.val, L), m') ∈ heatCone D s ε →
        (∀ a, Odd (θ' a) → m' a ≤ 1) → ∀ p : ℤ,
        familyValue (familyTwist θ' (heatCone D s ε) hA')
          (novikovSeries θ' (heatCone D s ε) hA' (fun d : ↥D => (d.val, (0 : ℤ))) χ)
          S b τ₁ v₁ ((d.val, L), m') p =
          if m' s = 0 ∧ m' ε = 0 ∧ 0 ≤ L then
            ω ^ (-(L + (ρHom d.val - (restrictBulk ι m').sum (fun u n => (n : ℤ) * lambdaPower u.1)))) •
              (y d (restrictBulk ι m') L).coeff p
          else 0 := by
  let θ_U : ↥U → ℤ := fun u => weight u.1
  let A₀ := glueCone D U
  let A' := heatCone D s ε
  let E₁ := novikovSeries θ_U A₀ hA₀ (fun d : ↥D => (d.val, (0 : ℤ))) (fun _ => 1)
  let E_χ' := novikovSeries θ' A' hA' (fun d : ↥D => (d.val, (0 : ℤ))) χ
  have hs_even : ¬ Odd (θ' s) := by rw [hθ'_s]; decide
  have hε_even : ¬ Odd (θ' ε) := by rw [hθ'_ε]; decide
  have heven_not_range : ∀ a : U', a ∉ Set.range ι → ¬ Odd (θ' a) := fun a ha => by
    rcases hrange_U' a ha with rfl | rfl
    · exact hs_even
    · exact hε_even
  have hnegω : -ω ≠ 0 := neg_ne_zero.mpr hω
  let φ_ext : ((N_grp × ℤ) × (↥U →₀ ℕ)) →+ ((N_grp × ℤ) × (U' →₀ ℕ)) :=
    (AddMonoidHom.id (N_grp × ℤ)).prodMap (Finsupp.mapDomain.addMonoidHom ι)
  have hφ_ext_apply : ∀ p : (N_grp × ℤ) × (↥U →₀ ℕ),
      φ_ext p = (p.1, p.2.embDomain ι.toEmbedding) := fun p =>
    Prod.ext rfl (Finsupp.embDomain_eq_mapDomain ι.toEmbedding p.2).symm
  have hφ_ext_inj : Function.Injective φ_ext := by
    intro a b h
    rw [hφ_ext_apply, hφ_ext_apply] at h
    exact Prod.ext (congrArg (Prod.fst : (N_grp × ℤ) × (U' →₀ ℕ) → N_grp × ℤ) h)
      (Finsupp.embDomain_injective ι.toEmbedding
        (congrArg (Prod.snd : (N_grp × ℤ) × (U' →₀ ℕ) → U' →₀ ℕ) h))
  let χ_ext : ((N_grp × ℤ) × (↥U →₀ ℕ)) → ℂ := fun p =>
    (-ω) ^ (-ρHom p.1.1) * ω ^ (-p.1.2 + p.2.sum (fun u n => (n : ℤ) * lambdaPower u.1))
  have hχ_ext0 : χ_ext 0 = 1 := by
    dsimp only [χ_ext]
    change (-ω) ^ (-ρHom 0) * ω ^ (-(0 : ℤ) + (0 : ↥U →₀ ℕ).sum _) = 1
    rw [map_zero, neg_zero, zpow_zero, Finsupp.sum_zero_index, add_zero, zpow_zero, one_mul]
  have hχ_ext_add : ∀ a b : (N_grp × ℤ) × (↥U →₀ ℕ), χ_ext (a + b) = χ_ext a * χ_ext b := by
    intro a b
    dsimp only [χ_ext]
    have hsum : (a.2 + b.2).sum (fun u n => (n : ℤ) * lambdaPower u.1) =
        a.2.sum (fun u n => (n : ℤ) * lambdaPower u.1) +
        b.2.sum (fun u n => (n : ℤ) * lambdaPower u.1) :=
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring)
    change (-ω) ^ (-ρHom (a.1.1 + b.1.1)) *
        ω ^ (-(a.1.2 + b.1.2) + (a.2 + b.2).sum (fun u n => (n : ℤ) * lambdaPower u.1)) = _
    rw [map_add, neg_add, zpow_add₀ hnegω, hsum,
      show -(a.1.2 + b.1.2) + (a.2.sum (fun u n => (n : ℤ) * lambdaPower u.1) +
        b.2.sum (fun u n => (n : ℤ) * lambdaPower u.1)) =
        (-a.1.2 + a.2.sum (fun u n => (n : ℤ) * lambdaPower u.1)) +
        (-b.1.2 + b.2.sum (fun u n => (n : ℤ) * lambdaPower u.1)) by ring,
      zpow_add₀ hω]
    ring
  let Φ_ext : TwistKernel (familyTwist θ_U A₀ hA₀) (familyTwist θ' A' hA') :=
    TwistKernel.monomial (familyTwist θ_U A₀ hA₀) (familyTwist θ' A' hA') φ_ext χ_ext hχ_ext0
      hχ_ext_add
      (fun p hp _ => by
        obtain ⟨h1, h2⟩ := (glueCone_mem D U p).mp ((familyTwist_mem_K θ_U A₀ hA₀ p).mp hp)
        rw [hφ_ext_apply, familyTwist_mem_K, mem_heatCone]
        refine ⟨h1, ?_⟩
        have hs0 : (p.2.embDomain ι.toEmbedding) s = 0 :=
          Finsupp.embDomain_of_notMem_range _ _ _ hs_not_range
        have hε0 : (p.2.embDomain ι.toEmbedding) ε = 0 :=
          Finsupp.embDomain_of_notMem_range _ _ _ hε_not_range
        dsimp only
        rw [hs0, hε0]
        omega)
      (fun p _ _ => by
        rw [hφ_ext_apply, familyTwist_good, familyTwist_good,
          ← good_restrict_iff ι θ_U θ' hθ'_ι heven_not_range, restrictBulk_embDomain])
      (fun p q _ _ => by
        rw [hφ_ext_apply, hφ_ext_apply, familyTwist_sgn, familyTwist_sgn,
          bulkCrossExp_restrict ι θ_U θ' hθ'_ι heven_not_range,
          restrictBulk_embDomain, restrictBulk_embDomain])
      (fun q => {(q.1, restrictBulk ι q.2)})
      (fun p _ _ => by
        rw [hφ_ext_apply, Finset.mem_singleton, restrictBulk_embDomain])
  have hwt_ext : ∀ p q, p ∈ (familyTwist θ_U A₀ hA₀).K → Φ_ext.ker p q ≠ 0 →
      glueWeight ν weight U p = wt' q := by
    intro p q _ hne
    rw [TwistKernel.monomial_ker] at hne
    have hq : φ_ext p = q := by
      by_contra h
      exact hne (ite_eq_right h)
    rw [← hq, hφ_ext_apply, hwt'_apply, hwtL_apply, glueWeight_apply]
    congr 1
    rw [Finsupp.embDomain_eq_mapDomain, Finsupp.sum_mapDomain_index_inj ι.toEmbedding.injective]
    exact Finsupp.sum_congr fun u _ => by
      change (p.2 u : ℤ) * weight u.1 = (p.2 u : ℤ) * θ' (ι u)
      rw [hθ'_ι u]
  have hE_ext : ∀ d : ↥D, Φ_ext.hom (E₁ d) = E_χ' d := by
    intro d
    refine TwistSeries.ext_of_mem fun q hqK hqg => ?_
    rw [Φ_ext.hom_coeff (E₁ d) ⟨hqK, hqg⟩, TwistKernel.monomial_src, Finset.sum_singleton,
      TwistKernel.monomial_ker]
    dsimp only [E₁, E_χ']
    have hqKg : q ∈ (familyTwist θ' A' hA').K ∧ (familyTwist θ' A' hA').good q := ⟨hqK, hqg⟩
    rw [novikovSeries_def, novikovSeries_def, familySeries_coeff, familySeries_coeff,
      ite_eq_left hqKg]
    by_cases hq : q = ((d.val, 0), 0)
    · subst hq
      have hrb : restrictBulk ι (0 : U' →₀ ℕ) = 0 := map_zero _
      have hφ0 : φ_ext ((d.val, 0), 0) = ((d.val, 0), 0) := by
        rw [hφ_ext_apply, Finsupp.embDomain_zero]
      have h0Kg : ((d.val, (0 : ℤ)), (0 : ↥U →₀ ℕ)) ∈ (familyTwist θ_U A₀ hA₀).K ∧
          (familyTwist θ_U A₀ hA₀).good ((d.val, 0), 0) :=
        ⟨(familyTwist_mem_K θ_U A₀ hA₀ _).mpr ((glueCone_mem D U _).mpr ⟨d.2, le_rfl⟩),
          (familyTwist_good θ_U A₀ hA₀ _).mpr fun _ _ => Nat.zero_le _⟩
      dsimp only
      rw [hrb, hφ0, ite_eq_left rfl, ite_eq_left h0Kg, ite_eq_left rfl, ite_eq_left rfl, mul_one]
      dsimp only [χ_ext]
      rw [neg_zero, Finsupp.sum_zero_index, add_zero, zpow_zero, mul_one]
      exact hχ_eq d
    · rw [ite_eq_right hq]
      by_cases hp : (q.1, restrictBulk ι q.2) = ((d.val, 0), 0)
      · have hne : φ_ext (q.1, restrictBulk ι q.2) ≠ q := by
          rw [hp, hφ_ext_apply, Finsupp.embDomain_zero]
          exact Ne.symm hq
        rw [ite_eq_right hne, zero_mul]
      · rw [ite_eq_right hp, ite_self, mul_zero]
  obtain ⟨τ₁, v₁, hFP₁, hMV₁_raw⟩ := FactorPair.push hSD₀ Φ_ext hwt_ext
    (fun p _ hne => by
      rw [TwistKernel.monomial_ker] at hne
      exact hφ_ext_inj ((by by_contra h; exact hne (ite_eq_right h) : φ_ext p = 0).trans
        (map_zero φ_ext).symm))
    hE_ext hFP₀
  refine ⟨τ₁, v₁, hFP₁, fun d L m' hmem hgood p => ?_⟩
  rw [hMV₁_raw ((d.val, L), m') ((familyTwist_mem_K θ' A' hA' _).mpr hmem)
    ((familyTwist_good θ' A' hA' _).mpr hgood) p, TwistKernel.monomial_src, Finset.sum_singleton,
    TwistKernel.monomial_ker, hφ_ext_apply, hMV₀ d L (restrictBulk ι m') p]
  dsimp only
  have hemb_iff : (restrictBulk ι m').embDomain ι.toEmbedding = m' ↔ m' s = 0 ∧ m' ε = 0 := by
    constructor
    · intro h
      rw [← h]
      exact ⟨Finsupp.embDomain_of_notMem_range _ _ _ hs_not_range,
        Finsupp.embDomain_of_notMem_range _ _ _ hε_not_range⟩
    · rintro ⟨hs0, hε0⟩
      refine Finsupp.ext fun a => ?_
      by_cases ha : a ∈ Set.range ι
      · obtain ⟨u, rfl⟩ := ha
        exact (Finsupp.embDomain_apply_self ι.toEmbedding _ u).trans (restrictBulk_apply ι m' u)
      · rw [Finsupp.embDomain_of_notMem_range _ _ _ ha]
        rcases hrange_U' a ha with rfl | rfl
        · exact hs0.symm
        · exact hε0.symm
  by_cases hcond : m' s = 0 ∧ m' ε = 0 ∧ 0 ≤ L
  · have hpair : ((d.val, L), (restrictBulk ι m').embDomain ι.toEmbedding) = ((d.val, L), m') :=
      Prod.ext rfl (hemb_iff.mpr ⟨hcond.1, hcond.2.1⟩)
    rw [ite_eq_left hcond, ite_eq_left hpair, smul_smul]
    congr 1
    dsimp only [χ_ext]
    rw [neg_eq_neg_one_mul, mul_zpow,
      show (-1 : ℂ) ^ (-ρHom d.val) * ω ^ (-ρHom d.val) *
        ω ^ (-L + (restrictBulk ι m').sum (fun u n => (n : ℤ) * lambdaPower u.1)) *
        (-1 : ℂ) ^ (ρHom d.val) =
        ((-1 : ℂ) ^ (-ρHom d.val) * (-1 : ℂ) ^ (ρHom d.val)) *
        (ω ^ (-ρHom d.val) * ω ^ (-L + (restrictBulk ι m').sum (fun u n => (n : ℤ) * lambdaPower u.1))) by
        ring,
      ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), neg_add_cancel, zpow_zero, one_mul,
      ← zpow_add₀ hω]
    congr 1
    ring
  · rw [ite_eq_right hcond]
    by_cases hse : m' s = 0 ∧ m' ε = 0
    · have hLneg : L < 0 := by omega
      have h0 : familyValue (familyTwist θ_U A₀ hA₀) E₁ S b τ₀ v₀
          ((d.val, L), restrictBulk ι m') p = 0 :=
        familyValue_eq_zero E₁ S b τ₀ v₀ _ (fun h => by
          have hge : 0 ≤ L := ((glueCone_mem D U _).mp ((familyTwist_mem_K θ_U A₀ hA₀ _).mp h.1)).2
          omega) p
      rw [← hMV₀ d L (restrictBulk ι m') p, h0, smul_zero]
    · rw [ite_eq_right (fun h => hse (hemb_iff.mp (congrArg Prod.snd h))), zero_smul]

/-- Step 3 of the finite heat evolution: apply the stationary phase, divisor, and scalar flow on
`heatCone D s ε` via `TwistKernel.flow` and `exists_factorPair_flow`. -/
theorem heat_flow_step
    {N_grp B U' H : Type} [AddCommGroup N_grp] [LinearOrder B] [LinearOrder U']
    [Ring H] [Algebra ℂ H]
    (D : AddSubmonoid N_grp) (am : N_grp →+ ℤ) (U : Finset B)
    (weight lambdaPower : B → ℤ)
    (s ε : U') (hsε : s ≠ ε) (ι : ↥U ↪o U')
    (hs_not_range : s ∉ Set.range ι) (hε_not_range : ε ∉ Set.range ι)
    (hrange_U' : ∀ a : U', a ∉ Set.range ι → a = s ∨ a = ε)
    (θ' : U' → ℤ) (hθ'_ι : ∀ u : ↥U, θ' (ι u) = weight u.1)
    (hθ'_s : θ' s = 0) (hθ'_ε : θ' ε = -2)
    (lamPow' : U' → ℤ) (hlamPow'_ι : ∀ u : ↥U, lamPow' (ι u) = lambdaPower u.1)
    (hA' : ∀ x ∈ heatCone D s ε, {fs : List ((N_grp × ℤ) × (U' →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ heatCone D s ε ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (ν ρHom : N_grp →+ ℤ) (hν_even : ∀ d : N_grp, Even (ν d))
    (wtL : (N_grp × ℤ) →+ ℤ) (hwtL_apply : ∀ l : N_grp × ℤ, wtL l = ν l.1 - 2 * l.2)
    (wt' : ((N_grp × ℤ) × (U' →₀ ℕ)) →+ ℤ)
    (hwt'_apply : ∀ (l : N_grp × ℤ) (m : U' →₀ ℕ),
      wt' (l, m) = wtL l + m.sum (fun a e => (e : ℤ) * θ' a))
    {N_b : ℕ} (b : Module.Basis (Fin N_b) ℂ H) (deg : Fin N_b → ℕ)
    (u₀ r₀ : Fin N_b) (hbu : b u₀ = 1) (hdu : deg u₀ = 0) (hdr_ev : Even (deg r₀))
    (Hc : ℤ → Submodule ℂ H)
    (S : Fin N_b → ↥D × (Fin N_b →₀ ℕ) → ℕ → H) (wD : ↥D → ℤ)
    (hSu : ∀ t d (P : Fin N_b →₀ ℕ) k,
      ((P u₀ : ℂ) + 1) • S t (d, P + Finsupp.single u₀ 1) k =
        if k = 0 then 0 else S t (d, P) (k - 1))
    (δ : ↥D → ℂ) (N_op : H →ₗ[ℂ] H) (ηr_coeff : ℂ)
    (hSr : ∀ t d (P : Fin N_b →₀ ℕ) k,
      ((P r₀ : ℂ) + 1) • S t (d, P + Finsupp.single r₀ 1) k =
        δ d • S t (d, P) k + if k = 0 then 0 else N_op (S t (d, P) (k - 1)))
    (hηr_deg : ηr_coeff ≠ 0 → deg r₀ = 2)
    (hδ_eq : ∀ d : ↥D, -(ρHom d.val : ℂ) = δ d * ηr_coeff)
    (r : ℕ) (ω : ℂ) (χ : ↥D → ℂ)
    (hSD' : SolutionData (familyTwist θ' (heatCone D s ε) hA')
      Hc wt' (heatRank am ε)
      (novikovSeries θ' (heatCone D s ε) hA' (fun d : ↥D => (d.val, (0 : ℤ))) χ)
      S b (fun i => (deg i : ℤ)) wD)
    (y : ↥D → (↥U →₀ ℕ) → ℤ → LaurentPolynomial H)
    (τ₁ : (N_grp × ℤ) × (U' →₀ ℕ) → H)
    (v₁ : (N_grp × ℤ) × (U' →₀ ℕ) → Polynomial H)
    (hFP₁ : FactorPair (familyTwist θ' (heatCone D s ε) hA') Hc wt' 1 τ₁ v₁)
    (hMV₁ : ∀ (d : ↥D) (L : ℤ) (m' : U' →₀ ℕ), ((d.val, L), m') ∈ heatCone D s ε →
      (∀ a, Odd (θ' a) → m' a ≤ 1) → ∀ p : ℤ,
      familyValue (familyTwist θ' (heatCone D s ε) hA')
        (novikovSeries θ' (heatCone D s ε) hA' (fun d : ↥D => (d.val, (0 : ℤ))) χ)
        S b τ₁ v₁ ((d.val, L), m') p =
        if m' s = 0 ∧ m' ε = 0 ∧ 0 ≤ L then
          ω ^ (-(L + (ρHom d.val - (restrictBulk ι m').sum (fun u n => (n : ℤ) * lambdaPower u.1)))) •
            (y d (restrictBulk ι m') L).coeff p
        else 0) :
    ∃ (τ₂ : (N_grp × ℤ) × (U' →₀ ℕ) → H) (v₂ : (N_grp × ℤ) × (U' →₀ ℕ) → Polynomial H),
      FactorPair (familyTwist θ' (heatCone D s ε) hA') Hc wt' 1 τ₂ v₂ ∧
      ∀ (d : ↥D) (n_q : ℤ) (m : ↥U →₀ ℕ) (A_s : ℕ),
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
          else 0) := by
  let θ_U : ↥U → ℤ := fun u => weight u.1
  let A' := heatCone D s ε
  let rk' := heatRank am ε
  let E_χ' := novikovSeries θ' A' hA' (fun d : ↥D => (d.val, (0 : ℤ))) χ
  have hs_even : ¬ Odd (θ' s) := by rw [hθ'_s]; decide
  have hε_even : ¬ Odd (θ' ε) := by rw [hθ'_ε]; decide
  have heven_not_range : ∀ a : U', a ∉ Set.range ι → ¬ Odd (θ' a) := fun a ha => by
    rcases hrange_U' a ha with rfl | rfl
    · exact hs_even
    · exact hε_even
  have hwtL_even : ∀ l : N_grp × ℤ, Even (wtL l) := fun l => by
    rw [hwtL_apply]
    exact (hν_even l.1).sub (even_two_mul l.2)
  let gs : (N_grp × ℤ) × (U' →₀ ℕ) := ((0, 0), Finsupp.single s 1)
  let σ : ((N_grp × ℤ) × (U' →₀ ℕ)) →+ ℕ :=
    (Finsupp.applyAddHom s).comp (AddMonoidHom.snd (N_grp × ℤ) (U' →₀ ℕ))
  have hσ_gs : σ gs = 1 := Finsupp.single_eq_same
  let κ : ((N_grp × ℤ) × (U' →₀ ℕ)) →+ ℂ :=
    { toFun := fun p => -(ρHom p.1.1 : ℂ) - (p.1.2 : ℂ) +
        ((p.2.sum (fun a n => (n : ℤ) * lamPow' a) : ℤ) : ℂ)
      map_zero' := by
        change -(ρHom 0 : ℂ) - (0 : ℤ) + (((0 : U' →₀ ℕ).sum _ : ℤ) : ℂ) = 0
        rw [map_zero, Finsupp.sum_zero_index]
        simp
      map_add' := fun a b => by
        have hsum : (a.2 + b.2).sum (fun u n => (n : ℤ) * lamPow' u) =
            a.2.sum (fun u n => (n : ℤ) * lamPow' u) + b.2.sum (fun u n => (n : ℤ) * lamPow' u) :=
          Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring)
        change -(ρHom (a.1.1 + b.1.1) : ℂ) - ((a.1.2 + b.1.2 : ℤ) : ℂ) +
          (((a.2 + b.2).sum (fun u n => (n : ℤ) * lamPow' u) : ℤ) : ℂ) = _
        rw [map_add, hsum]
        push_cast
        ring }
  have hgs_K : ∀ p ∈ (familyTwist θ' A' hA').K, p + gs ∈ (familyTwist θ' A' hA').K := by
    intro p hp
    obtain ⟨h1, h2⟩ := (mem_heatCone D s ε p).mp ((familyTwist_mem_K θ' A' hA' p).mp hp)
    rw [familyTwist_mem_K, mem_heatCone]
    refine ⟨by simpa [gs] using h1, ?_⟩
    show 0 ≤ 3 * (p.1.2 + 0) + (((p.2 + Finsupp.single s 1 : U' →₀ ℕ) s : ℕ) : ℤ) +
      2 * (((p.2 + Finsupp.single s 1 : U' →₀ ℕ) ε : ℕ) : ℤ)
    rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.add_apply,
      Finsupp.single_eq_of_ne hsε.symm, add_zero]
    push_cast
    omega
  have hgs_sgnl : ∀ p, (familyTwist θ' A' hA').sgn gs p = 1 := fun p => by
    rw [familyTwist_sgn, bulkCrossExp_def]
    have hz : (Finsupp.single s 1 : U' →₀ ℕ).sum (fun j n => n *
        p.2.sum (fun k nk => if Odd (θ' j) ∧ Odd (θ' k) ∧ k < j then nk else 0)) = 0 := by
      simp only [Finsupp.sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjs : j = s := Finset.mem_singleton.mp (Finsupp.support_single_subset hj)
      rw [hjs]
      have hz2 : (∑ x ∈ p.2.support,
          if Odd (θ' s) ∧ Odd (θ' x) ∧ x < s then p.2 x else 0) = 0 :=
        Finset.sum_eq_zero fun k _ => ite_eq_right fun h => hs_even h.1
      rw [hz2, mul_zero]
    rw [hz, pow_zero]
  have hgs_sgnr : ∀ p, (familyTwist θ' A' hA').sgn p gs = 1 := fun p => by
    rw [familyTwist_sgn, bulkCrossExp_def]
    have hz : p.2.sum (fun j n => n * (Finsupp.single s 1 : U' →₀ ℕ).sum (fun k nk =>
        if Odd (θ' j) ∧ Odd (θ' k) ∧ k < j then nk else 0)) = 0 := by
      simp only [Finsupp.sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hz2 : (∑ k ∈ (Finsupp.single s 1 : U' →₀ ℕ).support,
          if Odd (θ' j) ∧ Odd (θ' k) ∧ k < j then (Finsupp.single s 1 : U' →₀ ℕ) k else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hks : k = s := Finset.mem_singleton.mp (Finsupp.support_single_subset hk)
        rw [hks]
        exact ite_eq_right fun h => hs_even h.2.1
      rw [hz2, mul_zero]
    rw [hz, pow_zero]
  let src_flow : ((N_grp × ℤ) × (U' →₀ ℕ)) → Finset ((N_grp × ℤ) × (U' →₀ ℕ)) := fun q =>
    (Finset.range (q.2 s + 1)).image fun a => (q.1, q.2 - Finsupp.single s a)
  have hsrc_flow : ∀ p (a : ℕ), p ∈ src_flow (p + a • gs) := by
    intro p a
    refine Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr ?_, Prod.ext ?_ ?_⟩
    · show a < (p.2 + a • Finsupp.single s 1 : U' →₀ ℕ) s + 1
      rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
      omega
    · show p.1 + a • (0 : N_grp × ℤ) = p.1
      rw [smul_zero, add_zero]
    · refine Finsupp.ext fun u => ?_
      show (p.2 + a • Finsupp.single s 1 : U' →₀ ℕ) u - (Finsupp.single s a) u = p.2 u
      rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      by_cases hus : u = s
      · rw [hus, Finsupp.single_eq_same, Finsupp.single_eq_same, mul_one, Nat.add_sub_cancel]
      · rw [Finsupp.single_eq_of_ne hus, Finsupp.single_eq_of_ne hus,
          mul_zero, add_zero, Nat.sub_zero]
  let Φ_flow := TwistKernel.flow (familyTwist θ' A' hA') gs σ hσ_gs κ hgs_K hgs_sgnl hgs_sgnr
    src_flow hsrc_flow
  let scale : ℂ := (1 - (r : ℂ)) * ω
  let c_γ : ℂ := 1 - ((r + 1 : ℕ) : ℂ) / 2
  have hηu_vanish : ∀ a : ℕ, 3 * (-1 : ℤ) + (a : ℤ) < 0 →
      PowerSeries.coeff a (PowerSeries.C (-scale) * stationaryPhase ℂ) = 0 := by
    intro a ha
    rw [PowerSeries.coeff_C_mul, stationaryPhase_coeff, ite_eq_left (by omega), mul_zero]
  have hγ_vanish : ∀ a : ℕ, 3 * (0 : ℤ) + (a : ℤ) < 0 →
      PowerSeries.coeff a (PowerSeries.rescale c_γ (PowerSeries.exp ℂ)) = 0 := fun _ ha => by omega
  have hηr_vanish : ∀ a : ℕ, 3 * (0 : ℤ) + (a : ℤ) < 0 →
      PowerSeries.coeff a (PowerSeries.C ηr_coeff * PowerSeries.X) = 0 := fun _ ha => by omega
  let γ := sShiftSeries θ' D s ε hA' 0 (PowerSeries.rescale c_γ (PowerSeries.exp ℂ))
  let ηu := sShiftSeries θ' D s ε hA' (-1) (PowerSeries.C (-scale) * stationaryPhase ℂ)
  let ηr := sShiftSeries θ' D s ε hA' 0 (PowerSeries.C ηr_coeff * PowerSeries.X)
  have hηr_single : ∀ g, ηr.coeff g = if g = gs then ηr_coeff else 0 := by
    intro g
    rw [sShiftSeries_coeff θ' D s ε hsε hs_even hA' 0 _ hηr_vanish]
    by_cases hg : g = gs
    · subst hg
      simp [gs]
    · rw [ite_eq_right hg]
      by_cases h1 : g.1 = (0, 0) ∧ g.2 = Finsupp.single s (g.2 s)
      · rw [ite_eq_left h1, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
        have hne1 : g.2 s ≠ 1 := by
          intro h1s
          apply hg
          exact Prod.ext h1.1 (by rw [h1.2, h1s])
        rw [ite_eq_right hne1, mul_zero]
      · exact ite_eq_right h1
  have hE_flow : ∀ d g, (Φ_flow.hom (E_χ' d)).coeff g =
      ∑ᶠ i : ℕ, ((i.factorial : ℂ)⁻¹ * δ d ^ i) * (E_χ' d * ηr ^ i).coeff g := by
    intro d g
    refine TwistKernel.flow_hom_coeff gs σ hσ_gs κ hgs_K hgs_sgnl hgs_sgnr src_flow hsrc_flow
      (fun g hg => by
        rw [familyTwist_good] at hg ⊢
        intro j hj
        have hjs : j ≠ s := fun h => hs_even (h ▸ hj)
        show g.2 j + (Finsupp.single s 1 : U' →₀ ℕ) j ≤ 1
        rw [Finsupp.single_eq_of_ne hjs, add_zero]
        exact hg j hj)
      (E_χ' d) ηr ((d.val, 0), 0) (χ d) ηr_coeff (δ d)
      (fun q => by
        dsimp only [E_χ']
        rw [novikovSeries_def, familySeries_coeff]
        by_cases hq : q = ((d.val, 0), 0)
        · subst hq
          rw [ite_eq_left ⟨(familyTwist_mem_K θ' A' hA' _).mpr ((mem_heatCone D s ε _).mpr ⟨d.2, by simp⟩),
            (familyTwist_good θ' A' hA' _).mpr fun _ _ => Nat.zero_le _⟩, ite_eq_left rfl,
            ite_eq_left rfl]
        · rw [ite_eq_right hq, ite_self, ite_eq_right hq])
      (fun q => by
        rw [hηr_single q]
        split_ifs <;> rfl)
      (by
        change -(ρHom d.val : ℂ) - (0 : ℤ) + (((0 : U' →₀ ℕ).sum _ : ℤ) : ℂ) = δ d * ηr_coeff
        rw [Finsupp.sum_zero_index]
        simpa using hδ_eq d)
      g
  have hΦ_rk : ∀ p q, p ∈ (familyTwist θ' A' hA').K → Φ_flow.ker p q ≠ 0 → rk' p ≤ rk' q := by
    intro p q _ hne
    rw [TwistKernel.flow_ker] at hne
    have hq : p + (σ q - σ p) • gs = q := by
      by_contra h
      exact hne (ite_eq_right h)
    rw [← hq, map_add, map_nsmul]
    have hgs_rk : rk' gs = 1 := by
      rw [heatRank_apply]
      simp [gs, hsε]
    rw [hgs_rk, nsmul_eq_mul, mul_one]
    omega
  have hΦ_wt : ∀ p q, p ∈ (familyTwist θ' A' hA').K → Φ_flow.ker p q ≠ 0 → wt' p = wt' q := by
    intro p q _ hne
    rw [TwistKernel.flow_ker] at hne
    have hq : p + (σ q - σ p) • gs = q := by
      by_contra h
      exact hne (ite_eq_right h)
    rw [← hq, map_add, map_nsmul]
    have hgs_wt : wt' gs = 0 := by
      rw [hwt'_apply, hwtL_apply]
      simp [hθ'_s]
    rw [hgs_wt, smul_zero, add_zero]
  obtain ⟨τ₂, v₂, hFP₂, hMV₂_raw⟩ := exists_factorPair_flow hSD' u₀ r₀ hbu
    (by exact_mod_cast hdu) (by exact_mod_cast hdr_ev) hSu δ N_op hSr
    (familyTwist_comm_of_even_weight θ' A' hA' wtL hwtL_even wt' hwt'_apply)
    Φ_flow hΦ_rk hΦ_wt ηu ηr γ
    (fun g hg => by
      rw [sShiftSeries_coeff θ' D s ε hsε hs_even hA' (-1) _ hηu_vanish] at hg
      have h1 : g.1 = (0, -1) ∧ g.2 = Finsupp.single s (g.2 s) := by
        by_contra h; exact hg (ite_eq_right h)
      rw [ite_eq_left h1, PowerSeries.coeff_C_mul, stationaryPhase_coeff] at hg
      have h3 : ¬ g.2 s < 3 := fun hlt => hg (by rw [ite_eq_left hlt, mul_zero])
      rw [heatRank_apply, congrArg Prod.fst h1.1, congrArg Prod.snd h1.1, h1.2,
        Finsupp.degree_single, Finsupp.single_eq_of_ne hsε.symm, map_zero]
      omega)
    (fun g hg => by
      rw [hηr_single] at hg
      have h1 : g = gs := by by_contra h; exact hg (ite_eq_right h)
      subst h1
      rw [heatRank_apply]
      simp [gs, hsε])
    (fun g hg => by
      rw [sShiftSeries_coeff θ' D s ε hsε hs_even hA' (-1) _ hηu_vanish] at hg
      have h1 : g.1 = (0, -1) ∧ g.2 = Finsupp.single s (g.2 s) := by
        by_contra h; exact hg (ite_eq_right h)
      rw [hwt'_apply, h1.1, hwtL_apply, h1.2, Finsupp.sum_single_index (by simp), hθ'_s]
      simp)
    (fun g hg => by
      rw [hηr_single] at hg
      have h1 : g = gs := by by_contra h; exact hg (ite_eq_right h)
      subst h1
      have hne : ηr_coeff ≠ 0 := by simpa using hg
      rw [hηr_deg hne, hwt'_apply, hwtL_apply]
      simp [hθ'_s])
    (fun g hg => by
      rw [sShiftSeries_coeff θ' D s ε hsε hs_even hA' 0 _ hγ_vanish] at hg
      have h1 : g.1 = (0, 0) ∧ g.2 = Finsupp.single s (g.2 s) := by
        by_contra h; exact hg (ite_eq_right h)
      rw [hwt'_apply, h1.1, hwtL_apply, h1.2, Finsupp.sum_single_index (by simp), hθ'_s]
      simp)
    (by
      rw [sShiftSeries_coeff θ' D s ε hsε hs_even hA' 0 _ hγ_vanish]
      have h0 : ((0 : (N_grp × ℤ) × (U' →₀ ℕ)).1 = (0, 0) ∧
          (0 : (N_grp × ℤ) × (U' →₀ ℕ)).2 = Finsupp.single s ((0 : (N_grp × ℤ) × (U' →₀ ℕ)).2 s)) :=
        ⟨rfl, by simp⟩
      rw [ite_eq_left h0]
      simp [PowerSeries.coeff_rescale, PowerSeries.coeff_exp])
    hE_flow hFP₁
  have hprod_series : ∀ j_idx i_idx : ℕ,
      γ * ηu ^ j_idx * ηr ^ i_idx =
        sShiftSeries θ' D s ε hA' (-(j_idx : ℤ))
          (PowerSeries.rescale c_γ (PowerSeries.exp ℂ) *
           (PowerSeries.C (-scale) * stationaryPhase ℂ) ^ j_idx *
           (PowerSeries.C ηr_coeff * PowerSeries.X) ^ i_idx) := by
    intro j_idx i_idx
    have h1 : ∀ a : ℕ, 3 * ((j_idx : ℤ) * (-1 : ℤ)) + (a : ℤ) < 0 →
        PowerSeries.coeff a ((PowerSeries.C (-scale) * stationaryPhase ℂ) ^ j_idx) = 0 := by
      intro a ha
      rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul,
        stationaryPhase_pow_coeff_eq_zero_of_lt j_idx a (by omega), mul_zero]
    have h2 : ∀ a : ℕ, 3 * (0 + (j_idx : ℤ) * (-1 : ℤ)) + (a : ℤ) < 0 →
        PowerSeries.coeff a (PowerSeries.rescale c_γ (PowerSeries.exp ℂ) *
          (PowerSeries.C (-scale) * stationaryPhase ℂ) ^ j_idx) = 0 := by
      intro a ha
      rw [PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab => ?_
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      rw [h1 ab.2 (by omega), mul_zero]
    have h3 : ∀ a : ℕ, 3 * ((i_idx : ℤ) * 0) + (a : ℤ) < 0 →
        PowerSeries.coeff a ((PowerSeries.C ηr_coeff * PowerSeries.X) ^ i_idx) = 0 := by
      intro a ha; omega
    dsimp only [γ, ηu, ηr]
    rw [sShiftSeries_pow θ' D s ε hsε hs_even hA' (-1) _ hηu_vanish j_idx,
      sShiftSeries_pow θ' D s ε hsε hs_even hA' 0 _ hηr_vanish i_idx,
      sShiftSeries_mul θ' D s ε hsε hs_even hA' 0 _ _ _ hγ_vanish h1,
      sShiftSeries_mul θ' D s ε hsε hs_even hA' _ _ _ _ h2 h3]
    congr 1
    ring
  refine ⟨τ₂, v₂, hFP₂, fun d n_q m A_s hmgood hqK z_arg M hM => ?_⟩
  let q := ((d.val, n_q), m.embDomain ι.toEmbedding + Finsupp.single s A_s)
  have hqgood : (familyTwist θ' A' hA').good q := by
    rw [familyTwist_good]
    intro a ha
    have ha_ne_s : a ≠ s := fun h => hs_even (h ▸ ha)
    show (m.embDomain ι.toEmbedding) a + (Finsupp.single s A_s) a ≤ 1
    rw [Finsupp.single_eq_of_ne ha_ne_s, add_zero]
    exact (good_restrict_iff ι θ_U θ' hθ'_ι heven_not_range (m.embDomain ι.toEmbedding)).mp
      (by rw [restrictBulk_embDomain]; exact hmgood) a ha
  rw [hMV₂_raw q ((familyTwist_mem_K θ' A' hA' q).mpr hqK) hqgood z_arg M hM]
  refine Finset.sum_congr rfl fun j_idx _ => congrArg _ (Finset.sum_congr rfl fun i_idx _ =>
    congrArg _ (congrArg _ ?_))
  let P_ji : PowerSeries ℂ := PowerSeries.rescale c_γ (PowerSeries.exp ℂ) *
    (PowerSeries.C (-scale) * stationaryPhase ℂ) ^ j_idx *
    (PowerSeries.C ηr_coeff * PowerSeries.X) ^ i_idx
  have hP_ji_vanish : ∀ a : ℕ, 3 * (-(j_idx : ℤ)) + (a : ℤ) < 0 →
      PowerSeries.coeff a P_ji = 0 := by
    intro a ha
    dsimp only [P_ji]
    rw [mul_assoc, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun xy hxy => ?_
    have hsum1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
    rw [PowerSeries.coeff_mul]
    have h0 : ∑ uv ∈ Finset.HasAntidiagonal.antidiagonal xy.2,
        PowerSeries.coeff uv.1 ((PowerSeries.C (-scale) * stationaryPhase ℂ) ^ j_idx) *
        PowerSeries.coeff uv.2 ((PowerSeries.C ηr_coeff * PowerSeries.X) ^ i_idx) = 0 := by
      refine Finset.sum_eq_zero fun uv huv => ?_
      have hsum2 := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
      rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul,
        stationaryPhase_pow_coeff_eq_zero_of_lt j_idx uv.1 (by omega), mul_zero, zero_mul]
    rw [h0, mul_zero]
  let L : ℤ := n_q + (j_idx : ℤ)
  let k : ℤ := (ρHom d.val - m.sum (fun u n => (n : ℤ) * lambdaPower u.1)) + L
  let q0 : (N_grp × ℤ) × (U' →₀ ℕ) := ((d.val, L), m.embDomain ι.toEmbedding)
  have hκ_q0 : κ q0 = -(k : ℂ) := by
    change -(ρHom d.val : ℂ) - (L : ℂ) +
      (((m.embDomain ι.toEmbedding).sum (fun a n => (n : ℤ) * lamPow' a) : ℤ) : ℂ) = -(k : ℂ)
    have hsum1 : (m.embDomain ι.toEmbedding).sum (fun a n => (n : ℤ) * lamPow' a) =
        m.sum (fun u n => (n : ℤ) * lambdaPower u.1) := by
      rw [Finsupp.embDomain_eq_mapDomain, Finsupp.sum_mapDomain_index_inj ι.toEmbedding.injective]
      exact Finsupp.sum_congr fun u _ => by
        change (m u : ℤ) * lamPow' (ι u) = (m u : ℤ) * lambdaPower u.1
        rw [hlamPow'_ι u]
    rw [hsum1]
    dsimp only [k]
    push_cast
    ring
  have hinner_flow : ∀ a₁ : ℕ,
      ∑ q' ∈ Φ_flow.src ((d.val, L), m.embDomain ι.toEmbedding + Finsupp.single s a₁),
        Φ_flow.ker q' ((d.val, L), m.embDomain ι.toEmbedding + Finsupp.single s a₁) •
          familyValue (familyTwist θ' A' hA') E_χ' S b τ₁ v₁ q' (z_arg + j_idx + i_idx) =
      if 0 ≤ L then
        ((-(k : ℂ)) ^ a₁ * (a₁.factorial : ℂ)⁻¹) •
          (ω ^ (-k) • (y d m L).coeff (z_arg + j_idx + i_idx))
      else 0 := by
    intro a₁
    let p₁ : (N_grp × ℤ) × (U' →₀ ℕ) := ((d.val, L), m.embDomain ι.toEmbedding + Finsupp.single s a₁)
    have hp₁s : p₁.2 s = a₁ := by
      show (m.embDomain ι.toEmbedding) s + (Finsupp.single s a₁) s = a₁
      rw [Finsupp.embDomain_of_notMem_range _ _ _ hs_not_range, Finsupp.single_eq_same, zero_add]
    have hq0_s : q0.2 s = 0 := Finsupp.embDomain_of_notMem_range _ _ _ hs_not_range
    have hq0_ε : q0.2 ε = 0 := Finsupp.embDomain_of_notMem_range _ _ _ hε_not_range
    have hq0_mem : q0 ∈ Φ_flow.src p₁ := by
      rw [TwistKernel.flow_src]
      refine Finset.mem_image.mpr ⟨a₁, Finset.mem_range.mpr (by omega), Prod.ext rfl ?_⟩
      refine Finsupp.ext fun u => ?_
      show (m.embDomain ι.toEmbedding + Finsupp.single s a₁) u - (Finsupp.single s a₁) u =
        (m.embDomain ι.toEmbedding) u
      rw [Finsupp.add_apply, Nat.add_sub_cancel]
    rw [Finset.sum_eq_single q0]
    · have hker : Φ_flow.ker q0 p₁ = (-(k : ℂ)) ^ a₁ * (a₁.factorial : ℂ)⁻¹ := by
        rw [TwistKernel.flow_ker]
        have hσdiff : σ p₁ - σ q0 = a₁ := by
          change p₁.2 s - q0.2 s = a₁
          rw [hp₁s, hq0_s, Nat.sub_zero]
        rw [hσdiff, hκ_q0]
        have hadd : q0 + a₁ • gs = p₁ := by
          refine Prod.ext (by show (d.val, L) + a₁ • (0 : N_grp × ℤ) = (d.val, L); simp) ?_
          show m.embDomain ι.toEmbedding + a₁ • Finsupp.single s 1 =
            m.embDomain ι.toEmbedding + Finsupp.single s a₁
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        exact ite_eq_left hadd
      rw [hker]
      by_cases hL : 0 ≤ L
      · rw [ite_eq_left hL]
        have hq0K : q0 ∈ A' := by
          rw [mem_heatCone]
          refine ⟨d.2, ?_⟩
          change 0 ≤ 3 * L + (q0.2 s : ℤ) + 2 * (q0.2 ε : ℤ)
          rw [hq0_s, hq0_ε]
          omega
        have hq0g : ∀ a, Odd (θ' a) → q0.2 a ≤ 1 :=
          (good_restrict_iff ι θ_U θ' hθ'_ι heven_not_range q0.2).mp
            (by rw [show restrictBulk ι q0.2 = m from restrictBulk_embDomain ι m]; exact hmgood)
        rw [hMV₁ d L q0.2 hq0K hq0g (z_arg + j_idx + i_idx),
          ite_eq_left ⟨hq0_s, hq0_ε, hL⟩,
          show restrictBulk ι q0.2 = m from restrictBulk_embDomain ι m]
        have hk_comm : L + (ρHom d.val - m.sum (fun u n => (n : ℤ) * lambdaPower u.1)) = k :=
          add_comm _ _
        rw [hk_comm]
      · rw [ite_eq_right hL]
        have hq0nK : q0 ∉ A' := by
          rw [mem_heatCone]
          rintro ⟨-, hle⟩
          change 0 ≤ 3 * L + (q0.2 s : ℤ) + 2 * (q0.2 ε : ℤ) at hle
          rw [hq0_s, hq0_ε] at hle
          omega
        rw [familyValue_eq_zero E_χ' S b τ₁ v₁ q0
          (fun h => hq0nK ((familyTwist_mem_K θ' A' hA' q0).mp h.1)), smul_zero]
    · intro q' hq' hne
      rw [TwistKernel.flow_src] at hq'
      by_cases hq'K : q' ∈ (familyTwist θ' A' hA').K ∧ (familyTwist θ' A' hA').good q'
      swap
      · rw [familyValue_eq_zero E_χ' S b τ₁ v₁ q' hq'K, smul_zero]
      have hq'1 : q'.1 = (d.val, L) := by
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hq'
        rfl
      have hq'2 : q'.2 s ≠ 0 := by
        intro hs0
        apply hne
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq'
        have ha_eq : a = a₁ := by
          have h1 : a₁ - a = 0 := by
            simpa [Finsupp.single_eq_same,
              Finsupp.embDomain_of_notMem_range _ _ _ hs_not_range] using hs0
          have ha_le : a ≤ a₁ := by
            have hlt := Finset.mem_range.mp ha
            rw [hp₁s] at hlt
            omega
          omega
        subst a
        refine Prod.ext rfl (Finsupp.ext fun u => ?_)
        show (m.embDomain ι.toEmbedding + Finsupp.single s a₁) u - (Finsupp.single s a₁) u =
          (m.embDomain ι.toEmbedding) u
        rw [Finsupp.add_apply, Nat.add_sub_cancel]
      have hmv0 : familyValue (familyTwist θ' A' hA') E_χ' S b τ₁ v₁ q' (z_arg + j_idx + i_idx) = 0 := by
        rw [show q' = ((d.val, L), q'.2) from Prod.ext hq'1 rfl,
          hMV₁ d L q'.2 (hq'1 ▸ (familyTwist_mem_K θ' A' hA' q').mp hq'K.1)
            ((familyTwist_good θ' A' hA' q').mp hq'K.2), ite_eq_right (fun h => hq'2 h.1)]
      rw [hmv0, smul_zero]
    · exact fun h => absurd hq0_mem h
  let emb : ℕ × ℕ → ((N_grp × ℤ) × (U' →₀ ℕ)) × ((N_grp × ℤ) × (U' →₀ ℕ)) :=
    fun ab => (((d.val, L), m.embDomain ι.toEmbedding + Finsupp.single s ab.1),
      ((0, -(j_idx : ℤ)), Finsupp.single s ab.2))
  have hinj : Function.Injective emb := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have h2 : Finsupp.single s b₁ = Finsupp.single s b₂ := congrArg (fun x => x.2.2) h
    have hb : b₁ = b₂ := by simpa using DFunLike.congr_fun h2 s
    have h1 : m.embDomain ι.toEmbedding + Finsupp.single s a₁ =
        m.embDomain ι.toEmbedding + Finsupp.single s a₂ := congrArg (fun x => x.1.2) h
    have ha : a₁ = a₂ := by
      have := DFunLike.congr_fun (add_left_cancel h1) s
      simpa using this
    exact Prod.ext ha hb
  have hcoeff_prod : ∀ x, (γ * ηu ^ j_idx * ηr ^ i_idx).coeff x =
      if x.1 = (0, -(j_idx : ℤ)) ∧ x.2 = Finsupp.single s (x.2 s) then
        PowerSeries.coeff (x.2 s) P_ji else 0 := fun x => by
    rw [hprod_series j_idx i_idx,
      sShiftSeries_coeff θ' D s ε hsε hs_even hA' (-(j_idx : ℤ)) P_ji hP_ji_vanish]
  have hmem_of_ne : ∀ p ∈ (familyTwist θ' A' hA').anti q,
      ((familyTwist θ' A' hA').sgn p.1 p.2 * (γ * ηu ^ j_idx * ηr ^ i_idx).coeff p.2) •
        (∑ q' ∈ Φ_flow.src p.1, Φ_flow.ker q' p.1 •
          familyValue (familyTwist θ' A' hA') E_χ' S b τ₁ v₁ q' (z_arg + j_idx + i_idx)) ≠ 0 →
      p ∈ (Finset.HasAntidiagonal.antidiagonal A_s).image emb := by
    intro p hp hne
    obtain ⟨-, -, hsum⟩ := ((familyTwist θ' A' hA').mem_anti q p).mp hp
    have hp2 : p.2.1 = (0, -(j_idx : ℤ)) ∧ p.2.2 = Finsupp.single s (p.2.2 s) := by
      by_contra h
      apply hne
      rw [hcoeff_prod, ite_eq_right h, mul_zero, zero_smul]
    have hp1_1 : p.1.1 = (d.val, L) := by
      have hfst := congrArg Prod.fst hsum
      rw [Prod.fst_add, hp2.1] at hfst
      refine Prod.ext ?_ ?_
      · have := congrArg (Prod.fst : N_grp × ℤ → N_grp) hfst
        simpa using this
      · have := congrArg (Prod.snd : N_grp × ℤ → ℤ) hfst
        rw [Prod.snd_add] at this
        dsimp only [q, L] at this ⊢
        omega
    have hp1_2 : p.1.2 = m.embDomain ι.toEmbedding + Finsupp.single s (p.1.2 s) := by
      have hsnd := congrArg Prod.snd hsum
      rw [Prod.snd_add, hp2.2] at hsnd
      refine Finsupp.ext fun u => ?_
      have hu := DFunLike.congr_fun hsnd u
      rw [Finsupp.add_apply] at hu
      by_cases hus : u = s
      · rw [hus, Finsupp.add_apply, Finsupp.embDomain_of_notMem_range _ _ _ hs_not_range,
          Finsupp.single_eq_same, zero_add]
      · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hus, add_zero]
        rw [Finsupp.single_eq_of_ne hus, add_zero] at hu
        dsimp only [q] at hu
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hus, add_zero] at hu
        exact hu
    refine Finset.mem_image.mpr ⟨(p.1.2 s, p.2.2 s), Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_, ?_⟩
    · have hs_eq := DFunLike.congr_fun (congrArg Prod.snd hsum) s
      dsimp only [q] at hs_eq
      rw [Prod.snd_add, Finsupp.add_apply, Finsupp.add_apply,
        Finsupp.embDomain_of_notMem_range _ _ _ hs_not_range,
        Finsupp.single_eq_same, zero_add] at hs_eq
      exact hs_eq
    · exact Prod.ext (Prod.ext hp1_1.symm hp1_2.symm) (Prod.ext hp2.1.symm hp2.2.symm)
  have hsum_anti :
      (∑ p ∈ (familyTwist θ' A' hA').anti q,
        ((familyTwist θ' A' hA').sgn p.1 p.2 * (γ * ηu ^ j_idx * ηr ^ i_idx).coeff p.2) •
          ∑ q' ∈ Φ_flow.src p.1, Φ_flow.ker q' p.1 •
            familyValue (familyTwist θ' A' hA') E_χ' S b τ₁ v₁ q' (z_arg + j_idx + i_idx)) =
      ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal A_s,
        if emb ab ∈ (familyTwist θ' A' hA').anti q then
          ((familyTwist θ' A' hA').sgn (emb ab).1 (emb ab).2 *
            (γ * ηu ^ j_idx * ηr ^ i_idx).coeff (emb ab).2) •
            ∑ q' ∈ Φ_flow.src (emb ab).1, Φ_flow.ker q' (emb ab).1 •
              familyValue (familyTwist θ' A' hA') E_χ' S b τ₁ v₁ q' (z_arg + j_idx + i_idx)
        else 0 := by
    symm
    rw [← Finset.sum_image (f := fun p =>
      if p ∈ (familyTwist θ' A' hA').anti q then
        ((familyTwist θ' A' hA').sgn p.1 p.2 * (γ * ηu ^ j_idx * ηr ^ i_idx).coeff p.2) •
          ∑ q' ∈ Φ_flow.src p.1, Φ_flow.ker q' p.1 •
            familyValue (familyTwist θ' A' hA') E_χ' S b τ₁ v₁ q' (z_arg + j_idx + i_idx)
      else 0) (fun _ _ _ _ h => hinj h), Finset.sum_ite_mem]
    refine Finset.sum_subset Finset.inter_subset_right ?_
    intro p hp hnot
    by_contra hne
    exact hnot (Finset.mem_inter.mpr ⟨hmem_of_ne p hp hne, hp⟩)
  rw [hsum_anti]
  by_cases hL : 0 ≤ L
  · rw [ite_eq_left hL, Finset.sum_smul]
    refine Finset.sum_congr rfl fun ab hab => ?_
    have hsum_ab := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    have hsgn1 : (familyTwist θ' A' hA').sgn (emb ab).1 (emb ab).2 = 1 := by
      rw [familyTwist_sgn, bulkCrossExp_def]
      have hz : (emb ab).1.2.sum (fun j n => n * (Finsupp.single s ab.2 : U' →₀ ℕ).sum (fun k nk =>
          if Odd (θ' j) ∧ Odd (θ' k) ∧ k < j then nk else 0)) = 0 := by
        simp only [Finsupp.sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hz2 : (∑ k ∈ (Finsupp.single s ab.2 : U' →₀ ℕ).support,
            if Odd (θ' j) ∧ Odd (θ' k) ∧ k < j then (Finsupp.single s ab.2 : U' →₀ ℕ) k else 0) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hks : k = s := Finset.mem_singleton.mp (Finsupp.support_single_subset hk)
          subst hks
          exact ite_eq_right fun h => hs_even h.2.1
        rw [hz2, mul_zero]
      rw [hz, pow_zero]
    by_cases hmem : emb ab ∈ (familyTwist θ' A' hA').anti q
    · rw [ite_eq_left hmem, hsgn1, one_mul, hcoeff_prod]
      dsimp only [emb]
      simp only [Finsupp.single_eq_same, and_self, ↓reduceIte]
      rw [hinner_flow ab.1, ite_eq_left hL, smul_smul]
    · rw [ite_eq_right hmem]
      symm
      have h2neg : 3 * (-(j_idx : ℤ)) + (ab.2 : ℤ) < 0 := by
        by_contra hge
        apply hmem
        refine ((familyTwist θ' A' hA').mem_anti q (emb ab)).mpr ⟨?_, ?_, ?_⟩
        · rw [familyTwist_mem_K, mem_heatCone]
          refine ⟨d.2, ?_⟩
          dsimp only [emb]
          have hε0 : (m.embDomain ι.toEmbedding + Finsupp.single s ab.1) ε = 0 := by
            rw [Finsupp.add_apply, Finsupp.embDomain_of_notMem_range _ _ _ hε_not_range,
              Finsupp.single_eq_of_ne hsε.symm, add_zero]
          rw [hε0]
          omega
        · rw [familyTwist_mem_K, mem_heatCone]
          refine ⟨D.zero_mem, ?_⟩
          dsimp only [emb]
          simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hsε.symm]
          omega
        · refine Prod.ext (Prod.ext (add_zero _)
            (by rw [Prod.fst_add, Prod.snd_add]; dsimp only [emb, q, L]; omega)) ?_
          rw [Prod.snd_add]
          dsimp only [emb, q]
          rw [add_assoc, ← Finsupp.single_add, hsum_ab]
      rw [hP_ji_vanish ab.2 h2neg, zero_mul, zero_smul]
  · rw [ite_eq_right hL]
    refine Finset.sum_eq_zero fun ab _ => ?_
    split_ifs
    · dsimp only [emb]
      rw [hinner_flow ab.1, ite_eq_right hL, smul_zero]
    · rfl

end HodgeAtoms
