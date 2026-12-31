module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic
public import TauCeti.Geometry.Toric.Algebraic.Ray.Primitive
public import Mathlib.LinearAlgebra.Prod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.star_center_transport
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic.Linarith

/-!
# The star center data over a larger cell

The relation of a circuit and the coefficients of a lattice point of a cone over a cell, carried
to the generators of a cone over a larger cell which contains the extension of the first one.
-/

public section

namespace HodgeAtoms

open TauCeti.Toric

variable {N N₀ E E₀ ι κ : Type*} [AddCommGroup N] [AddCommGroup N₀] [AddCommGroup E] [Module ℝ E]
  [AddCommGroup E₀] [Module ℝ E₀] [Fintype ι] [Fintype κ]

/-- Coefficients on the generators of a cone become coefficients on the generators of a cone over
a larger cell, zero outside the extension of the first cone. -/
@[blueprint "generator_coefficients_extend"]
theorem exists_extend_coeff {i₀ : N₀ →+ E₀} {i : N →+ E} (hi : IsIntegralLattice i)
    {j : E₀ →ₗ[ℝ] E} (hj : Function.Injective j) {J : N₀ →+ N}
    (hJ : ∀ m, TauCeti.IsPrimitive m → TauCeti.IsPrimitive (J m)) (hcomm : ∀ m, i (J m) = j (i₀ m))
    {g₀ : ι → E₀ × ℝ} {n₀ : ι → N₀} {β₀ : ι → ℝ} (hg₀ : LinearIndependent ℝ g₀)
    (hn₀ : ∀ k, TauCeti.IsPrimitive (n₀ k)) (hβ₀ : ∀ k, 0 < β₀ k)
    (hgn₀ : ∀ k, i₀ (n₀ k) = β₀ k • (g₀ k).1)
    {g : κ → E × ℝ} {n : κ → N} {β : κ → ℝ} (hg : LinearIndependent ℝ g)
    (hn : ∀ k, TauCeti.IsPrimitive (n k)) (hβ : ∀ k, 0 < β k)
    (hgn : ∀ k, i (n k) = β k • (g k).1)
    (hface : ((PointedCone.hull ℝ (Set.range g₀)).map (j.prodMap LinearMap.id)).IsFaceOf
      (PointedCone.hull ℝ (Set.range g))) :
    ∃ m : ι → κ, Function.Injective m ∧
      (∀ k, g k ∈ (PointedCone.hull ℝ (Set.range g₀)).map (j.prodMap LinearMap.id) ↔
        ∃ a, m a = k) ∧
      ∀ s : ι → ℝ, (∀ a, Function.extend m s 0 (m a) = s a) ∧
        (∀ k, (¬ ∃ a, m a = k) → Function.extend m s 0 k = 0) ∧
        ∑ k, Function.extend m s 0 k • i (n k) = j (∑ a, s a • i₀ (n₀ a)) := by
  obtain ⟨m, hm, hmem, hnm⟩ :=
    exists_generator_match hi hj hJ hcomm hg₀ hn₀ hβ₀ hgn₀ hg hn hβ hgn hface
  refine ⟨m, hm, hmem, fun s => ⟨fun a => hm.extend_apply s 0 a,
    fun k hk => Function.extend_apply' s (0 : κ → ℝ) k hk, ?_⟩⟩
  rw [map_sum]
  refine (Fintype.sum_of_injective m hm _ _ (fun k hk => ?_) fun a => ?_).symm
  · rw [Function.extend_apply' s (0 : κ → ℝ) k hk, Pi.zero_apply, zero_smul]
  · rw [hm.extend_apply s 0 a, hnm a, hcomm, map_smul]

/-- The relation of a circuit, over a larger cell. -/
theorem exists_extend_circuit_relation {i₀ : N₀ →+ E₀} {i : N →+ E} (hi : IsIntegralLattice i)
    {j : E₀ →ₗ[ℝ] E} (hj : Function.Injective j) {J : N₀ →+ N}
    (hJ : ∀ m, TauCeti.IsPrimitive m → TauCeti.IsPrimitive (J m)) (hcomm : ∀ m, i (J m) = j (i₀ m))
    {g₀ : ι → E₀ × ℝ} {n₀ : ι → N₀} {β₀ : ι → ℝ} (hg₀ : LinearIndependent ℝ g₀)
    (hn₀ : ∀ k, TauCeti.IsPrimitive (n₀ k)) (hβ₀ : ∀ k, 0 < β₀ k)
    (hgn₀ : ∀ k, i₀ (n₀ k) = β₀ k • (g₀ k).1)
    {g : κ → E × ℝ} {n : κ → N} {β : κ → ℝ} (hg : LinearIndependent ℝ g)
    (hn : ∀ k, TauCeti.IsPrimitive (n k)) (hβ : ∀ k, 0 < β k)
    (hgn : ∀ k, i (n k) = β k • (g k).1)
    (hface : ((PointedCone.hull ℝ (Set.range g₀)).map (j.prodMap LinearMap.id)).IsFaceOf
      (PointedCone.hull ℝ (Set.range g)))
    {r₀ : ι → ℝ} (hr : ∑ k, r₀ k • i₀ (n₀ k) = 0) (hr0 : ∀ k, r₀ k ≠ 0) {R : ℝ}
    (hR0 : 0 < R) (hR : ∀ k, |r₀ k| ≤ R) (hRe : ∃ k, |r₀ k| = R)
    (hside : (∀ k, r₀ k ≠ R) ∨
      (∃ k, r₀ k = -R) ∧ (∃ k, r₀ k = R) ∧ ∀ t, ∃ k, k ≠ t ∧ 0 < r₀ k)
    {x : N₀} {e : ℝ} (hx : i₀ x = ∑ k, (if r₀ k < 0 then e⁻¹ else 0) • i₀ (n₀ k)) :
    ∃ r : κ → ℝ, ∑ k, r k • i (n k) = 0 ∧ r ≠ 0 ∧ (∀ k, |r k| ≤ R) ∧ (∃ k, |r k| = R) ∧
      ((∀ k, r k ≠ R) ∨ (∃ k, r k = -R) ∧ (∃ k, r k = R) ∧ ∀ t, ∃ k, k ≠ t ∧ 0 < r k) ∧
      i (J x) = ∑ k, (if r k < 0 then e⁻¹ else 0) • i (n k) ∧
      ∀ k, g k ∈ (PointedCone.hull ℝ (Set.range g₀)).map (j.prodMap LinearMap.id) ↔ r k ≠ 0 := by
  obtain ⟨m, hm, hmem, hext⟩ :=
    exists_extend_coeff hi hj hJ hcomm hg₀ hn₀ hβ₀ hgn₀ hg hn hβ hgn hface
  obtain ⟨h1, h2, h3⟩ := hext r₀
  set r := Function.extend m r₀ 0 with hrdef
  obtain ⟨k₀, hk₀⟩ := hRe
  refine ⟨r, by rw [h3, hr, map_zero], fun h => hr0 k₀ ((h1 k₀).symm.trans (congrFun h _)),
    fun k => ?_, ⟨m k₀, by rw [h1, hk₀]⟩, ?_, ?_, fun k => ?_⟩
  · by_cases hk : ∃ a, m a = k
    · obtain ⟨a, rfl⟩ := hk
      rw [h1]; exact hR a
    · rw [h2 k hk, abs_zero]; exact hR0.le
  · refine hside.imp (fun h k => ?_) fun ⟨⟨a, ha⟩, ⟨b, hb⟩, h⟩ =>
      ⟨⟨m a, by rw [h1, ha]⟩, ⟨m b, by rw [h1, hb]⟩, fun t => ?_⟩
    · by_cases hk : ∃ a, m a = k
      · obtain ⟨a, rfl⟩ := hk
        rw [h1]; exact h a
      · rw [h2 k hk]; exact hR0.ne
    · by_cases ht : ∃ a, m a = t
      · obtain ⟨a, rfl⟩ := ht
        obtain ⟨k, hk, hk'⟩ := h a
        exact ⟨m k, fun h => hk (hm h), by rw [h1]; exact hk'⟩
      · obtain ⟨k, -, hk'⟩ := h a
        exact ⟨m k, fun h => ht ⟨k, h⟩, by rw [h1]; exact hk'⟩
  · obtain ⟨h1', h2', h3'⟩ := hext fun k => if r₀ k < 0 then e⁻¹ else 0
    rw [hcomm, hx, ← h3']
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    by_cases hk : ∃ a, m a = k
    · obtain ⟨a, rfl⟩ := hk
      rw [h1', h1]
    · rw [h2' k hk, h2 k hk, ite_eq_right (lt_irrefl _)]
  · rw [hmem k]
    refine ⟨?_, fun h => by_contra fun hk => h (h2 k hk)⟩
    rintro ⟨a, rfl⟩
    rw [h1]; exact hr0 a

/-- The coefficients of a lattice point of a cone, over a larger cell. -/
theorem exists_extend_lattice_coeff {i₀ : N₀ →+ E₀} {i : N →+ E} (hi : IsIntegralLattice i)
    {j : E₀ →ₗ[ℝ] E} (hj : Function.Injective j) {J : N₀ →+ N}
    (hJ : ∀ m, TauCeti.IsPrimitive m → TauCeti.IsPrimitive (J m)) (hcomm : ∀ m, i (J m) = j (i₀ m))
    {g₀ : ι → E₀ × ℝ} {n₀ : ι → N₀} {β₀ : ι → ℝ} (hg₀ : LinearIndependent ℝ g₀)
    (hn₀ : ∀ k, TauCeti.IsPrimitive (n₀ k)) (hβ₀ : ∀ k, 0 < β₀ k)
    (hgn₀ : ∀ k, i₀ (n₀ k) = β₀ k • (g₀ k).1)
    {g : κ → E × ℝ} {n : κ → N} {β : κ → ℝ} (hg : LinearIndependent ℝ g)
    (hn : ∀ k, TauCeti.IsPrimitive (n k)) (hβ : ∀ k, 0 < β k)
    (hgn : ∀ k, i (n k) = β k • (g k).1)
    (hface : ((PointedCone.hull ℝ (Set.range g₀)).map (j.prodMap LinearMap.id)).IsFaceOf
      (PointedCone.hull ℝ (Set.range g)))
    {x : N₀} {a₀ : ι → ℝ} (hx : i₀ x = ∑ k, a₀ k • i₀ (n₀ k)) (ha0 : ∀ k, 0 < a₀ k)
    (ha1 : ∀ k, a₀ k < 1) :
    ∃ a : κ → ℝ, i (J x) = ∑ k, a k • i (n k) ∧ (∀ k, 0 ≤ a k) ∧ (∀ k, a k < 1) ∧
      ∀ k, a k ≠ 0 ↔
        g k ∈ (PointedCone.hull ℝ (Set.range g₀)).map (j.prodMap LinearMap.id) := by
  obtain ⟨m, hm, hmem, hext⟩ :=
    exists_extend_coeff hi hj hJ hcomm hg₀ hn₀ hβ₀ hgn₀ hg hn hβ hgn hface
  obtain ⟨h1, h2, h3⟩ := hext a₀
  refine ⟨Function.extend m a₀ 0, by rw [h3, hcomm, hx], fun k => ?_, fun k => ?_, fun k => ?_⟩
  · by_cases hk : ∃ a, m a = k
    · obtain ⟨a, rfl⟩ := hk
      rw [h1]; exact (ha0 a).le
    · rw [h2 k hk]
  · by_cases hk : ∃ a, m a = k
    · obtain ⟨a, rfl⟩ := hk
      rw [h1]; exact ha1 a
    · rw [h2 k hk]; exact one_pos
  · rw [hmem k]
    refine ⟨fun h => by_contra fun hk => h (h2 k hk), ?_⟩
    rintro ⟨a, rfl⟩
    rw [h1]; exact (ha0 a).ne'

end HodgeAtoms
