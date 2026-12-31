module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import TauCeti.RingTheory.NovikovSeries.Multiplication

public section

namespace HodgeAtoms

/-- If `algebraMap ℂ A h + v` is paired with `s` in a Novikov graph subalgebra `G`, where `v`
is topologically nilpotent with respect to the filtration `F` killed at `(0, 0)` by `hK`, and
the joint constant coefficient of `s` is `c`, then `h = c`. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.constant"]
theorem novikovGraph_constant
    {A : Type} [Ring A] [Algebra ℂ A]
    (F : ℕ → Ideal A)
    {MY σ : Type} [AddCommMonoid MY] (energy : MY →+ ℝ)
    (hpos : ∀ β : MY, β ≠ 0 → 0 < energy β)
    (G : Subalgebra ℂ (A × MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy)))
    (hK : ∀ (I : σ →₀ ℕ) (β : MY), ∃ m : ℕ, ∀ x s, (x, s) ∈ G → x ∈ F m →
        (MvPowerSeries.coeff I s).coeff β = 0)
    (v : A)
    (s : MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy))
    (h c : ℂ)
    (hnil : ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N, v ^ n ∈ F m)
    (hs : (algebraMap ℂ A h + v, s) ∈ G)
    (hc : (MvPowerSeries.constantCoeff s).coeff 0 = algebraMap ℂ (LaurentSeries ℂ) c) :
    h = c := by
  classical
  let B : Type := TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy
  let S : Type := MvPowerSeries σ B
  let _ : CommRing B :=
    (inferInstance : CommRing (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy))
  let _ : CommRing S :=
    (inferInstance : CommRing (MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy)))
  let _ : Algebra ℂ B :=
    (inferInstance : Algebra ℂ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy))
  let _ : Algebra ℂ S :=
    (inferInstance : Algebra ℂ (MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy)))
  have hv : (v, s - algebraMap ℂ S h) ∈ G := by
    have hsub := G.sub_mem hs (G.algebraMap_mem h)
    have hfst : algebraMap ℂ A h + v - algebraMap ℂ A h = v := add_sub_cancel_left _ _
    simpa [hfst] using hsub
  obtain ⟨m, hm⟩ := hK 0 0
  obtain ⟨N, hN⟩ := hnil m
  have hpow_mem : (v ^ N, (s - algebraMap ℂ S h) ^ N) ∈ G := by
    simpa using G.pow_mem hv N
  have hzero : (MvPowerSeries.coeff (0 : σ →₀ ℕ) ((s - algebraMap ℂ S h) ^ N)).coeff 0 = 0 :=
    hm _ _ hpow_mem (hN N le_rfl)
  have hmul_zero : ∀ a b : B, (a * b).coeff 0 = a.coeff 0 * b.coeff 0 := by
    intro a b
    have hnonneg : ∀ β : MY, 0 ≤ energy β := by
      intro β
      by_cases hβ : β = 0
      · rw [hβ, map_zero]
      · exact le_of_lt (hpos β hβ)
    have hsum := TauCeti.NovikovSeries.coeff_mul_eq_sum_of_injOn
      (a := a) (b := b) (h := (0 : MY))
      (F := ({((0 : MY), (0 : MY))} : Finset (MY × MY))) (f := id)
      (by simp)
      (by
        intro u v huv _ _
        have hE : energy u + energy v = 0 := by rw [← map_add, huv, map_zero]
        have hu0 : u = 0 := by
          by_contra hu
          have hlt : 0 < energy u + energy v := add_pos_of_pos_of_nonneg (hpos u hu) (hnonneg v)
          exact (lt_irrefl (0 : ℝ)) (hE ▸ hlt)
        have hv0 : v = 0 := by
          by_contra hv'
          have hlt : 0 < energy u + energy v := add_pos_of_nonneg_of_pos (hnonneg u) (hpos v hv')
          exact (lt_irrefl (0 : ℝ)) (hE ▸ hlt)
        exact ⟨(0, 0), by simp, by simp [hu0, hv0]⟩)
      (Set.injOn_id _)
    simpa using hsum
  have hpow_zero : ∀ (t : B) (n : ℕ), (t ^ n).coeff 0 = (t.coeff 0) ^ n := by
    intro t n
    induction n with
    | zero =>
      change (1 : B).coeff 0 = 1
      simp [TauCeti.NovikovSeries.coeff_one]
    | succ n ih =>
      rw [pow_succ, hmul_zero, ih, pow_succ]
  rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hpow_zero] at hzero
  have hbase : (MvPowerSeries.constantCoeff (s - algebraMap ℂ S h)).coeff 0 = 0 :=
    eq_zero_of_pow_eq_zero hzero
  have halg : (MvPowerSeries.constantCoeff (algebraMap ℂ S h)).coeff 0 =
      algebraMap ℂ (LaurentSeries ℂ) h := by
    rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.constantCoeff_C,
      TauCeti.NovikovSeries.algebraMap_apply, TauCeti.NovikovSeries.coeff_single_same]
  rw [map_sub, TauCeti.NovikovSeries.coeff_sub, hc, halg] at hbase
  have heq : algebraMap ℂ (LaurentSeries ℂ) c = algebraMap ℂ (LaurentSeries ℂ) h :=
    sub_eq_zero.mp hbase
  exact ((algebraMap ℂ (LaurentSeries ℂ)).injective heq).symm

end HodgeAtoms
