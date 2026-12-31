module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import TauCeti.RingTheory.NovikovSeries.TopologicalRing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.divisor_character.formal_exp.novikov_exp

public section

open scoped MvPowerSeries.WithPiTopology BigOperators

namespace HodgeAtoms

/-- A filtered exponential in `A` whose exponent `w` is paired in a coordinatewise-closed
Novikov graph subalgebra `G` with the zero-constant-term divisor remainder `r` is paired in `G`
with `NormedSpace.exp r`. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.exp"]
theorem novikovGraph_exp
    {A : Type} [Ring A] [Algebra ℂ A]
    (F : ℕ → Ideal A)
    {MY σ J : Type} [AddCommMonoid MY] [Fintype J] (energy : MY →+ ℝ)
    (hpos : ∀ β : MY, β ≠ 0 → 0 < energy β)
    (G : Subalgebra ℂ (A × MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy)))
    (hL : ∀ x s, (∀ (m : ℕ) (I : σ →₀ ℕ) (β : MY), ∃ x' s', (x', s') ∈ G ∧ x - x' ∈ F m ∧
        (MvPowerSeries.coeff I s').coeff β = (MvPowerSeries.coeff I s).coeff β) →
      (x, s) ∈ G)
    (w E : A)
    (D : J → MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy))
    (c q : J → ℂ)
    (hD : ∀ j, (MvPowerSeries.constantCoeff (D j)).coeff 0 = algebraMap ℂ (LaurentSeries ℂ) (c j)) :
    let coeffB := (@algebraMap (LaurentSeries ℂ)
      (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy) _
      TauCeti.NovikovSeries.instSemiring TauCeti.NovikovSeries.instAlgebra).comp
      (algebraMap ℂ (LaurentSeries ℂ))
    let r : MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy) :=
      ∑ j, D j * MvPowerSeries.C (coeffB (q j)) - MvPowerSeries.C (coeffB (∑ j, c j * q j))
    (w, r) ∈ G →
    (∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      E - ∑ k ∈ Finset.range n, ((Nat.factorial k : ℂ)⁻¹) • w ^ k ∈ F m) →
    (E, NormedSpace.exp r) ∈ G := by
  intro coeffB r hwr hE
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
  have hd : (MvPowerSeries.constantCoeff
      (∑ j : J, D j * MvPowerSeries.C (coeffB (q j)))).coeff 0 =
      algebraMap ℂ (LaurentSeries ℂ) (∑ j : J, c j * q j) := by
    simp only [map_sum, TauCeti.NovikovSeries.coeff_sum, map_mul, RingHom.comp_apply,
      MvPowerSeries.constantCoeff_C, coeffB, TauCeti.NovikovSeries.algebraMap_apply,
      TauCeti.NovikovSeries.coeff_mul_single_zero, Algebra.algebraMap_self, RingHom.id_apply, hD]
  have hjoint : ((MvPowerSeries.coeff (0 : σ →₀ ℕ) r).coeff (0 : MY)) = 0 := by
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    dsimp only [r]
    rw [map_sub, TauCeti.NovikovSeries.coeff_sub, hd, MvPowerSeries.constantCoeff_C]
    simp only [coeffB, RingHom.comp_apply, TauCeti.NovikovSeries.algebraMap_apply,
      TauCeti.NovikovSeries.coeff_single_same, Algebra.algebraMap_self, RingHom.id_apply,
      sub_self]
  let _ : CharZero (LaurentSeries ℂ) := Algebra.charZero_of_charZero ℂ _
  have hspec := novikovFormalExp_spec (σ := σ) (K := LaurentSeries ℂ) energy hpos
  dsimp only [] at hspec
  have hsmul_coeff : ∀ (a : ℂ) (f : S) (I : σ →₀ ℕ) (β : MY),
      (MvPowerSeries.coeff I (a • f)).coeff β =
        algebraMap ℂ (LaurentSeries ℂ) a * (MvPowerSeries.coeff I f).coeff β := by
    intro a f I β
    rw [Algebra.smul_def, MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C_mul,
      TauCeti.NovikovSeries.algebraMap_apply, TauCeti.NovikovSeries.coeff_single_zero_mul]
  apply hL E (NormedSpace.exp r)
  intro m I β
  obtain ⟨N₁, hN₁van, hN₁exp⟩ := hspec.1 r hjoint β I
  obtain ⟨N₂, hN₂⟩ := hE m
  let n : ℕ := max N₁ N₂
  refine ⟨∑ k ∈ Finset.range n, ((Nat.factorial k : ℂ)⁻¹) • w ^ k,
    ∑ k ∈ Finset.range n, ((Nat.factorial k : ℂ)⁻¹) • r ^ k, ?_,
    hN₂ n (le_max_right N₁ N₂), ?_⟩
  · have hpair :
        (∑ k ∈ Finset.range n, ((Nat.factorial k : ℂ)⁻¹) • w ^ k,
          ∑ k ∈ Finset.range n, ((Nat.factorial k : ℂ)⁻¹) • r ^ k) =
        ∑ k ∈ Finset.range n, ((Nat.factorial k : ℂ)⁻¹) • ((w, r) ^ k) := by
      have hsum : ∀ s : Finset ℕ,
          (∑ k ∈ s, ((Nat.factorial k : ℂ)⁻¹) • w ^ k,
            ∑ k ∈ s, ((Nat.factorial k : ℂ)⁻¹) • r ^ k) =
          ∑ k ∈ s, ((Nat.factorial k : ℂ)⁻¹) • ((w, r) ^ k) := by
        intro s
        refine Finset.induction_on s ?_ ?_
        · rfl
        · intro k s hk ih
          rw [Finset.sum_insert hk, Finset.sum_insert hk, Finset.sum_insert hk, ← ih]
          rfl
      exact hsum (Finset.range n)
    rw [hpair]
    exact G.sum_mem (fun k _ => G.smul_mem (G.pow_mem hwr k) _)
  · rw [map_sum, TauCeti.NovikovSeries.coeff_sum]
    have hterm : ∀ k : ℕ,
        (MvPowerSeries.coeff I (((Nat.factorial k : ℂ)⁻¹) • r ^ k)).coeff β =
          (MvPowerSeries.coeff I (r ^ k)).coeff β * ((Nat.factorial k : LaurentSeries ℂ)⁻¹) := by
      intro k
      rw [hsmul_coeff, map_inv₀, map_natCast, mul_comm]
    simp_rw [hterm]
    rw [hN₁exp]
    symm
    apply Finset.sum_subset (Finset.range_mono (le_max_left N₁ N₂))
    intro k _ hk
    have hle : N₁ ≤ k := Nat.le_of_not_lt (by simpa [Finset.mem_range] using hk)
    rw [hN₁van k hle, zero_mul]

end HodgeAtoms
