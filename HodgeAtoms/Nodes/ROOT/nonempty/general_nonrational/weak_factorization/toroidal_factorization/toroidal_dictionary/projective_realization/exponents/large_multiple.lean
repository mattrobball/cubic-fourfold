module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_subdivision
public import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Finiteness
public import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_cobordism_exists.graph_fan_exists.negative_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.projective_realization.exponents.linear_form
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# A large multiple of the support function dominates the generators of the dual semigroups

For a projective subdivision with negative support function `-ψ`, there is a single natural
number `N` such that, for every cell and every cone `σ`, adding `N` times the linear piece over
`σ` to any of finitely many chosen generators of the dual semigroup of `σ` dominates `N * (-ψ)`
on the whole positive orthant.
-/

public section

namespace HodgeAtoms

open Filter

universe u

/-- The data for the exponents of a projective subdivision: a negative support function `ψ`, its
integral linear pieces `m`, one natural number `N`, and finite generating sets `t` of the dual
semigroups of the cones, such that `N` times the linear piece over a cone plus any generator of
its dual semigroup dominates `N * (-ψ)` on the positive orthant. -/
theorem exists_exponents_data {K : ConeComplex.{u}} {Δ : K.Subdivision} (hproj : Δ.IsProjective)
    [∀ c : K.Cell, Fintype (K.rays c)] :
    ∃ (ψ : ∀ c : K.Cell, (K.rays c → ℝ) → ℝ)
      (m : ∀ (c : K.Cell) (σ : PointedCone ℝ (K.rays c → ℝ)), σ ∈ (Δ.fan c).cones →
        (K.rays c → ℝ) →ₗ[ℝ] ℝ)
      (N : ℕ)
      (t : ∀ (c : K.Cell) (σ : PointedCone ℝ (K.rays c → ℝ)), σ ∈ (Δ.fan c).cones →
        Finset (TauCeti.Toric.dualSemigroup (Δ.fan c).lattice σ)),
      (∀ (c : K.Cell) (σ : PointedCone ℝ (K.rays c → ℝ)) (hσ : σ ∈ (Δ.fan c).cones),
        AddSubmonoid.closure
          ((t c σ hσ) : Set (TauCeti.Toric.dualSemigroup (Δ.fan c).lattice σ)) = ⊤) ∧
      (∀ (c d : K.Cell) (h : K.rays d ⊆ K.rays c), K.faceLE d c →
        ∀ v : K.rays c → ℝ, 0 ≤ v → (∀ r : K.rays c, r.1 ∉ K.rays d → v r = 0) →
          ψ c v = ψ d (LinearMap.funLeft ℝ ℝ (Set.inclusion h) v)) ∧
      (∀ (c : K.Cell) (σ : PointedCone ℝ (K.rays c → ℝ)) (hσ : σ ∈ (Δ.fan c).cones)
        (n : K.rays c → ℤ), ∃ k : ℤ, m c σ hσ (K.cellLattice c n) = (k : ℝ)) ∧
      (∀ (c : K.Cell) (σ : PointedCone ℝ (K.rays c → ℝ)) (hσ : σ ∈ (Δ.fan c).cones)
        (v : K.rays c → ℝ), 0 ≤ v →
          -ψ c v ≤ (-m c σ hσ) v ∧ ((-m c σ hσ) v = -ψ c v ↔ v ∈ σ)) ∧
      (∀ (c : K.Cell) (v : K.rays c → ℝ), 0 ≤ v → v ≠ 0 → ψ c v < 0) ∧
      ∀ (c : K.Cell) (σ : PointedCone ℝ (K.rays c → ℝ)) (hσ : σ ∈ (Δ.fan c).cones)
        (g : TauCeti.Toric.dualSemigroup (Δ.fan c).lattice σ), g ∈ t c σ hσ →
        ∀ v : K.rays c → ℝ, 0 ≤ v →
          (N : ℝ) * (-ψ c v) ≤
            (N : ℝ) * (-m c σ hσ) v + (Δ.fan c).lattice.realCharacter g.1 v := by
  classical
  obtain ⟨ψ, hface, hmψ, hψneg⟩ := hproj.exists_negative
  choose m hint hm using hmψ
  have hm' : ∀ (c : K.Cell) (σ : PointedCone ℝ (K.rays c → ℝ)) (hσ : σ ∈ (Δ.fan c).cones)
      (v : K.rays c → ℝ), 0 ≤ v →
        -ψ c v ≤ (-m c σ hσ) v ∧ ((-m c σ hσ) v = -ψ c v ↔ v ∈ σ) := by
    intro c σ hσ v hv
    obtain ⟨h1, h2⟩ := hm c σ hσ v hv
    simp only [LinearMap.neg_apply]
    refine ⟨by linarith, ?_⟩
    constructor
    · intro hneg
      exact h2.1 (neg_inj.1 hneg)
    · intro hmem
      exact neg_inj.2 (h2.2 hmem)
  obtain ⟨hcell, -, -, -, -, -, -, -⟩ := PreConeComplex.isRegular_iff.1 K.isRegular
  haveI : Finite K.Cell := hcell
  haveI : Fintype K.Cell := Fintype.ofFinite _
  have ht0 : ∀ (c : K.Cell) (σ : PointedCone ℝ (K.rays c → ℝ)) (hσ : σ ∈ (Δ.fan c).cones),
      ∃ t : Finset (TauCeti.Toric.dualSemigroup (Δ.fan c).lattice σ),
        AddSubmonoid.closure
          ((t) : Set (TauCeti.Toric.dualSemigroup (Δ.fan c).lattice σ)) = ⊤ := by
    intro c σ hσ
    obtain ⟨S, hS, hSfin⟩ := AddMonoid.fg_iff.1
      (TauCeti.Toric.IsToricCone.fg_dualSemigroup ((Δ.fan c).isToricCone hσ) (Δ.fan c).lattice)
    exact ⟨hSfin.toFinset, by rw [Set.Finite.coe_toFinset]; exact hS⟩
  choose t ht using ht0
  have hs0 : ∀ (c : K.Cell) (σ' : PointedCone ℝ (K.rays c → ℝ)) (hσ' : σ' ∈ (Δ.fan c).cones),
      ∃ s : Finset (K.rays c → ℤ),
        σ' = PointedCone.hull ℝ (K.cellLattice c '' (s : Set _)) := by
    intro c σ' hσ'
    exact TauCeti.Toric.isLatticeRational_iff.1 ((Δ.fan c).isToricCone hσ').rational
  choose s hs using hs0
  have hev : ∀ᶠ N : ℕ in atTop,
      ∀ (c : K.Cell) (σ : (Δ.fan c).cones) (σ' : (Δ.fan c).cones)
        (g : t c σ.1 σ.2) (n : s c σ'.1 σ'.2),
        0 ≤ (N : ℝ) * ((-m c σ.1 σ.2) (K.cellLattice c n.1) -
            (-m c σ'.1 σ'.2) (K.cellLattice c n.1)) +
          (Δ.fan c).lattice.realCharacter g.1.1 (K.cellLattice c n.1) := by
    refine Filter.eventually_all.2 fun c => ?_
    haveI := (Δ.fan c).finite_cones.to_subtype
    refine Filter.eventually_all.2 fun σ => Filter.eventually_all.2 fun σ' =>
      Filter.eventually_all.2 fun g => Filter.eventually_all.2 fun n => ?_
    set w := K.cellLattice c n.1 with hw_def
    have hwσ' : w ∈ σ'.1 := by
      rw [hs c σ'.1 σ'.2]
      exact PointedCone.subset_hull ⟨n.1, n.2, rfl⟩
    have hw0 : 0 ≤ w := by
      have h1 : w ∈ (Δ.fan c).support := ((Δ.fan c).mem_support).2 ⟨σ'.1, σ'.2, hwσ'⟩
      rw [Δ.support_eq c] at h1
      exact (PointedCone.mem_positive ℝ _).1 h1
    by_cases hwσ : w ∈ σ.1
    · refine Filter.Eventually.of_forall fun N => ?_
      have hG : 0 ≤ (Δ.fan c).lattice.realCharacter g.1.1 w :=
        (TauCeti.Toric.mem_dualSemigroup (Δ.fan c).lattice g.1.1).1 g.1.2 hwσ
      have hle : (-m c σ'.1 σ'.2) w ≤ (-m c σ.1 σ.2) w := by
        have e1 := (hm' c σ'.1 σ'.2 w hw0).2.2 hwσ'
        have e2 := (hm' c σ.1 σ.2 w hw0).1
        linarith
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg N) (sub_nonneg.2 hle)) hG
    · have hδ : 0 < (-m c σ.1 σ.2) w - (-m c σ'.1 σ'.2) w := by
        have e1 := (hm' c σ'.1 σ'.2 w hw0).2.2 hwσ'
        have e2 := hm' c σ.1 σ.2 w hw0
        have hlt : -ψ c w < (-m c σ.1 σ.2) w :=
          lt_of_le_of_ne e2.1 (fun heq => hwσ (e2.2.1 heq.symm))
        linarith
      exact eventually_nat_mul_add_nonneg hδ
  obtain ⟨N, hN⟩ := hev.exists
  refine ⟨ψ, m, N, t, ht, hface, hint, hm', hψneg, fun c σ hσ g hg v hv => ?_⟩
  have hvsupp : v ∈ (Δ.fan c).support := by
    rw [Δ.support_eq c]
    exact (PointedCone.mem_positive ℝ _).2 hv
  obtain ⟨σ', hσ', hvσ'⟩ := ((Δ.fan c).mem_support).1 hvsupp
  have hF : ∀ w ∈ σ', 0 ≤ ((N : ℝ) • ((-m c σ hσ) - (-m c σ' hσ')) +
      (Δ.fan c).lattice.realCharacter g.1) w := by
    have hgen := linearForm_nonneg_on_hull
      (((N : ℝ) • ((-m c σ hσ) - (-m c σ' hσ'))) + (Δ.fan c).lattice.realCharacter g.1)
      (s := K.cellLattice c '' ↑(s c σ' hσ')) (by
        intro w hw
        obtain ⟨n, hn, rfl⟩ := hw
        have hnn := hN c ⟨σ, hσ⟩ ⟨σ', hσ'⟩ ⟨g, hg⟩ ⟨n, Finset.mem_coe.1 hn⟩
        simpa only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
          using hnn)
    intro w hw
    exact hgen w (by rw [← hs c σ' hσ']; exact hw)
  have hFv := hF v hvσ'
  have eσ' := (hm' c σ' hσ' v hv).2.2 hvσ'
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul] at hFv
  rw [eσ'] at hFv
  linarith

end HodgeAtoms
