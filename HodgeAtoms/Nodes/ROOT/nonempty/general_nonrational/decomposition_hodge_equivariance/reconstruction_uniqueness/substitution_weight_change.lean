module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.graded

public noncomputable section

open TauCeti
namespace HodgeAtoms

set_option quotPrecheck false

local notation "𝒮(" p "," e ")" => NovikovSeries
  (SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) _ e

/-- A monomial in homogeneous series carries its source weight, even if the
weights on the variables change under the coordinate map. -/
theorem novikovSuper_monomial_weight_change
    {D K : Type} [AddCommMonoid D] [LinearOrder K]
    (p : K → ZMod 2) (e : D →+ ℝ) (du : ℤ)
    (src tgt : D × (K →₀ ℕ) →+ ℤ)
    (hq : ∀ d, src (d,0) = tgt (d,0))
    (V : K → 𝒮(p,e))
    (hv : ∀ i d m k, (((V i).coeff d).coeff m).coeff k ≠ 0 →
      tgt (d,m) + du * k = src (0,Finsupp.single i 1))
    (t : D × (K →₀ ℕ)) (d : D) (n : K →₀ ℕ) (k : ℤ) :
    (((NovikovSeries.single t.1 1 *
      (List.map (fun i => V i ^ t.2 i) t.2.support.sort).prod).coeff d).coeff n).coeff k ≠ 0 →
      tgt (d,n) + du * k = src t := by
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
  have hV (i : K) (d : D) (m : K →₀ ℕ) :
      ((V i).coeff d).coeff m ∈ G (src (0,Finsupp.single i 1) - tgt (d,m)) := by
    intro k hk
    exact eq_sub_of_add_eq' (hv i d m k hk)
  have hone (d : D) (n : K →₀ ℕ) :
      ((1 : 𝒮(p,e)).coeff d).coeff n ∈ G (0 - tgt (d, n)) := by
    have h := novikovSuper_homogeneous_single (par := p) (energy := e) tgt h1 0 0 d n
    rwa [show ((0 : D), (0 : K →₀ ℕ)) = 0 from rfl, map_zero] at h
  have hpow (a : K) (m : ℕ) (d : D) (n : K →₀ ℕ) :
      ((V a ^ m).coeff d).coeff n ∈ G (src (0, Finsupp.single a m) - tgt (d, n)) := by
    induction m generalizing d n with
    | zero =>
      rw [pow_zero, Finsupp.single_zero, show ((0 : D), (0 : K →₀ ℕ)) = 0 from rfl, map_zero]
      exact hone d n
    | succ m ih =>
      have h := novikovSuper_homogeneous_mul hGmul tgt ih (hV a) d n
      rwa [← map_add, Prod.mk_add_mk, add_zero, ← Finsupp.single_add, ← pow_succ] at h
  have hmon (J : K →₀ ℕ) : ∀ d n, (((List.map (fun i => V i ^ J i) J.support.sort).prod).coeff d).coeff n ∈ G (src (0, J) - tgt (d, n)) := by
    induction J using Finsupp.induction_on_min with
    | zero =>
      intro d n
      rw [Finsupp.support_zero, Finset.sort_empty, List.map_nil, List.prod_nil,
        show ((0 : D), (0 : K →₀ ℕ)) = 0 from rfl, map_zero]
      exact hone d n
    | single_add a m J ha _ ih =>
      intro d n
      have h := novikovSuper_homogeneous_mul hGmul tgt (hpow a m) ih d n
      rwa [← map_add, Prod.mk_add_mk, add_zero, ← sortedProd_single_add V a m J ha] at h
  have h := novikovSuper_homogeneous_mul hGmul tgt
    (novikovSuper_homogeneous_single (par := p) (energy := e) tgt h1 t.1 0) (hmon t.2) d n
  rw [← hq, ← map_add, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta] at h
  intro hn
  have hh := h k hn
  omega

end HodgeAtoms
