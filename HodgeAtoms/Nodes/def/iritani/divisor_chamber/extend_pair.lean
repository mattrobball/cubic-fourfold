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

/-- Extension by zero from the original alphabet to the two marked letters. -/
theorem divisor_ext_push
    {N_grp B U' H : Type} [AddCommGroup N_grp] [LinearOrder B] [LinearOrder U']
    [Ring H] [Algebra ℂ H]
    (D : AddSubmonoid N_grp) (U : Finset B)
    (weight : B → ℤ)
    (s ε : U') (ι : ↥U ↪o U')
    (hs_not_range : s ∉ Set.range ι) (hε_not_range : ε ∉ Set.range ι)
    (hrange_U' : ∀ a : U', a ∉ Set.range ι → a = s ∨ a = ε)
    (θ' : U' → ℤ) (hθ'_ι : ∀ u : ↥U, θ' (ι u) = weight u.1)
    (hθ'_s : θ' s = 2) (hθ'_ε : θ' ε = 2)
    (hA₀ : ∀ x ∈ glueCone D U, {fs : List ((N_grp × ℤ) × (↥U →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ glueCone D U ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (A' : AddSubmonoid ((N_grp × ℤ) × (U' →₀ ℕ)))
    (hcone : ∀ g, g ∈ A' ↔ g.1.1 ∈ D ∧ (g.2 s : ℤ) + 2 * (g.2 ε : ℤ) ≤ g.1.2)
    (hA' : ∀ x ∈ A', {fs : List ((N_grp × ℤ) × (U' →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ A' ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (ν : N_grp →+ ℤ)
    (wtL : (N_grp × ℤ) →+ ℤ) (hwtL_apply : ∀ l : N_grp × ℤ, wtL l = ν l.1 - 2 * l.2)
    (wt' : ((N_grp × ℤ) × (U' →₀ ℕ)) →+ ℤ)
    (hwt'_apply : ∀ (l : N_grp × ℤ) (m : U' →₀ ℕ),
      wt' (l, m) = wtL l + m.sum (fun a e => (e : ℤ) * θ' a))
    {N_b : ℕ} (b : Module.Basis (Fin N_b) ℂ H) (deg : Fin N_b → ℕ)
    (Hc : ℤ → Submodule ℂ H)
    (rk₀ : ((N_grp × ℤ) × (↥U →₀ ℕ)) →+ ℤ)
    (S : Fin N_b → ↥D × (Fin N_b →₀ ℕ) → ℕ → H) (wD : ↥D → ℤ)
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
        (y d m L).coeff p) :
    ∃ (τ₁ : (N_grp × ℤ) × (U' →₀ ℕ) → H) (v₁ : (N_grp × ℤ) × (U' →₀ ℕ) → Polynomial H),
      FactorPair (familyTwist θ' A' hA') Hc wt' 1 τ₁ v₁ ∧
      ∀ (d : ↥D) (L : ℤ) (m' : U' →₀ ℕ), ((d.val, L), m') ∈ A' →
        (∀ a, Odd (θ' a) → m' a ≤ 1) → ∀ p : ℤ,
        familyValue (familyTwist θ' A' hA')
          (novikovSeries θ' A' hA' (fun d : ↥D => (d.val, (0 : ℤ))) (fun _ => 1))
          S b τ₁ v₁ ((d.val, L), m') p =
          if m' s = 0 ∧ m' ε = 0 then
            (y d (restrictBulk ι m') L).coeff p
          else 0 := by
  let θ_U : ↥U → ℤ := fun u => weight u.1
  let A₀ := glueCone D U
  let E₁ := novikovSeries θ_U A₀ hA₀ (fun d : ↥D => (d.val, (0 : ℤ))) (fun _ => 1)
  let E_χ' := novikovSeries θ' A' hA' (fun d : ↥D => (d.val, (0 : ℤ))) (fun _ => 1)
  have hs_even : ¬ Odd (θ' s) := by rw [hθ'_s]; decide
  have hε_even : ¬ Odd (θ' ε) := by rw [hθ'_ε]; decide
  have heven_not_range : ∀ a : U', a ∉ Set.range ι → ¬ Odd (θ' a) := fun a ha => by
    rcases hrange_U' a ha with rfl | rfl
    · exact hs_even
    · exact hε_even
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
  let Φ_ext : TwistKernel (familyTwist θ_U A₀ hA₀) (familyTwist θ' A' hA') :=
    TwistKernel.monomial (familyTwist θ_U A₀ hA₀) (familyTwist θ' A' hA') φ_ext (fun _ => 1) rfl
      (fun _ _ => (one_mul _).symm)
      (fun p hp _ => by
        obtain ⟨h1, h2⟩ := (glueCone_mem D U p).mp ((familyTwist_mem_K θ_U A₀ hA₀ p).mp hp)
        rw [hφ_ext_apply, familyTwist_mem_K, hcone]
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
  by_cases hcond : m' s = 0 ∧ m' ε = 0
  · have hpair : ((d.val, L), (restrictBulk ι m').embDomain ι.toEmbedding) = ((d.val, L), m') :=
      Prod.ext rfl (hemb_iff.mpr hcond)
    rw [ite_eq_left hcond,ite_eq_left hpair,one_smul]
  · rw [ite_eq_right hcond,ite_eq_right (fun h => hcond (hemb_iff.mp (congrArg Prod.snd h))),zero_smul]
end HodgeAtoms
