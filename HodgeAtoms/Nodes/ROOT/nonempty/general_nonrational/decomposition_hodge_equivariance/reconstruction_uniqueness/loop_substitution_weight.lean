module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.RingTheory.NovikovSeries.Multiplication
import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution.api
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.inverse

public noncomputable section

open TauCeti
open scoped Classical

namespace HodgeAtoms

set_option quotPrecheck false

local notation "𝓡[" p "," e "," L' "," D' "]" =>
  NovikovSeries (SuperMvPowerSeries p (AlgHom.id L' L')) D' e

/-- Loop bulk substitution preserves weighted homogeneity when the substituted variables and
source series are homogeneous for the same weight, with arbitrary integer coefficients on the
Laurent exponent and loop exponent. -/
theorem loopBulkSubstitution_weight_zero
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d)
    (hfin : ∀ C : ℝ, {d | e d < C}.Finite)
    (gr : D →+ ℤ) (du wz : ℤ) (wK : K → ℤ)
    {V : K → 𝓡[p, e, LaurentSeries ℂ, D]}
    (hV0 : ∀ i, ((V i).coeff 0).coeff 0 = 0)
    (hVd : ∀ (i : K) (d : D) (m : K →₀ ℕ) (k : ℤ),
      gr d + du * k + m.sum (fun j a => (a : ℤ) * wK j) ≠ wK i →
        (((V i).coeff d).coeff m).coeff k = 0)
    {f out : 𝓡[p, e, LaurentSeries (LaurentPolynomial ℂ), D]} {δ : ℤ}
    (hfd : ∀ (d : D) (m : K →₀ ℕ) (k z : ℤ),
      gr d + du * k + m.sum (fun j a => (a : ℤ) * wK j) + wz * z ≠ δ →
        ((((f.coeff d).coeff m).coeff k).coeff z = 0))
    (hsub : IsLoopBulkSubstitution p e V f out) :
    ∀ (d : D) (m : K →₀ ℕ) (k z : ℤ),
      gr d + du * k + m.sum (fun j a => (a : ℤ) * wK j) + wz * z ≠ δ →
        ((((out.coeff d).coeff m).coeff k).coeff z = 0) := by
  classical
  let G : ℤ → AddSubgroup (LaurentSeries ℂ) := fun m =>
    { carrier := {x | ∀ k : ℤ, x.coeff k ≠ 0 → du * k = m}
      zero_mem' := fun k hk => absurd rfl hk
      add_mem' := fun {x y} hx hy k hk => by
        by_cases h : x.coeff k = 0
        · exact hy k fun h1 => hk (by rw [HahnSeries.coeff_add, h, h1, add_zero])
        · exact hx k h
      neg_mem' := fun {x} hx k hk =>
        hx k fun h => hk (by rw [HahnSeries.coeff_neg, h, neg_zero]) }
  have hGmul : ∀ i j a b, a ∈ G i → b ∈ G j → a * b ∈ G (i + j) := by
    intro i j a b ha hb k hk
    rw [HahnSeries.coeff_mul] at hk
    obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    have h1 := ha p.1 (left_ne_zero_of_mul hne)
    have h2 := hb p.2 (right_ne_zero_of_mul hne)
    have h3 := (Finset.mem_antidiagonal.mp hp).2.2
    rw [← h3, mul_add, h1, h2]
  have h1 : (1 : LaurentSeries ℂ) ∈ G 0 := by
    intro k hk
    by_cases h : k = 0
    · rw [h, mul_zero]
    · exact absurd (HahnSeries.coeff_one.trans (ite_eq_right h)) hk
  let bulk : (K →₀ ℕ) →+ ℤ :=
    { toFun := fun m => m.sum fun j a => (a : ℤ) * wK j
      map_zero' := Finsupp.sum_zero_index
      map_add' := fun a b => Finsupp.sum_add_index'
        (fun _ => by rw [Nat.cast_zero, zero_mul])
        fun _ _ _ => by rw [Nat.cast_add, add_mul] }
  let deg : D × (K →₀ ℕ) →+ ℤ := gr.coprod bulk
  have hdeg : ∀ (d : D) (m : K →₀ ℕ),
      deg (d, m) = gr d + m.sum (fun j a => (a : ℤ) * wK j) := fun _ _ => rfl
  have hdeg_single : ∀ a : K, deg (0, Finsupp.single a 1) = wK a := by
    intro a
    rw [hdeg, map_zero, zero_add,
      Finsupp.sum_single_index (by rw [Nat.cast_zero, zero_mul])]
    simp
  have hVmem : ∀ (a : K) (d : D) (m : K →₀ ℕ),
      ((V a).coeff d).coeff m ∈ G (wK a - deg (d, m)) := by
    intro a d m k hk
    have hw := not_imp_comm.mp (hVd a d m k) hk
    have hd := hdeg d m
    linarith
  have hVmem' : ∀ (a : K) (d : D) (m : K →₀ ℕ),
      ((V a).coeff d).coeff m ∈ G (deg (0, Finsupp.single a 1) - deg (d, m)) := by
    intro a d m
    rw [hdeg_single a]
    exact hVmem a d m
  rw [isLoopBulkSubstitution_iff] at hsub
  intro d m k z hne
  obtain ⟨az, bz, hslice, hsubz⟩ := hsub z
  have hfmem : ∀ (d' : D) (m' : K →₀ ℕ),
      (az.coeff d').coeff m' ∈ G ((δ - wz * z) - deg (d', m')) := by
    intro d' m' k' hk'
    have hwfull : gr d' + du * k' + m'.sum (fun j a => (a : ℤ) * wK j) + wz * z = δ := by
      by_contra hnefull
      have hzero : ((((f.coeff d').coeff m').coeff k').coeff z) = 0 := hfd d' m' k' z hnefull
      rw [← (hslice d' m' k').1] at hzero
      exact hk' hzero
    have hd := hdeg d' m'
    linarith
  have hbz := novikovSuperSubstitution_homogeneous hp hfin hGmul deg h1 hV0 hVmem' hfmem hsubz d m
  by_contra hcoeff
  have hbz_ne : ((bz.coeff d).coeff m).coeff k ≠ 0 := by
    rw [(hslice d m k).2]
    exact hcoeff
  have hdu := hbz k hbz_ne
  have hd := hdeg d m
  exact hne (by linarith)

end HodgeAtoms
