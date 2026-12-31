module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Analysis.Complex.Basic

import TauCeti.FieldTheory.IsAlgClosed.Automorphism
import TauCeti.LinearAlgebra.TensorProduct.Basis
import Mathlib.Analysis.Complex.Polynomial.Basic

public section

open scoped TensorProduct

universe u

namespace HodgeAtoms

/-- Galois-stable complex subspaces of a scalar extension descend to the rational vector space. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.abstract_fixed_span.fixed_le_span.rational_fixed_span.rational_equations.galois_descent"]
theorem complexSubmodule_eq_span_of_algEquiv_stable
    (H : Type u) [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    (V : Submodule ℂ (ℂ ⊗[ℚ] H))
    (hV : ∀ (σ : ℂ ≃ₐ[ℚ] ℂ) (z : ℂ ⊗[ℚ] H),
      z ∈ V ↔ TensorProduct.map σ.toLinearMap (LinearMap.id : H →ₗ[ℚ] H) z ∈ V) :
    ∃ S : Submodule ℚ H,
      V = S.baseChange ℂ ∧
        ∀ x : H, (1 : ℂ) ⊗ₜ[ℚ] x ∈ V ↔ x ∈ S := by
  classical
  let S := (V.restrictScalars ℚ).comap (TensorProduct.mk ℚ ℂ H 1)
  have hle : S.baseChange ℂ ≤ V := Submodule.baseChange_le_iff_le_comap.mpr le_rfl
  refine ⟨S, le_antisymm ?_ hle, fun _ => Iff.rfl⟩
  let b := Module.finBasis ℚ H
  let c := b.baseChange ℂ
  by_contra h
  obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp h
  have hex : ∃ n, ∃ y ∈ V, y ∉ S.baseChange ℂ ∧ (c.repr y).support.card = n :=
    ⟨_, x, hx, hx', rfl⟩
  obtain ⟨w, hw, hw', hcard⟩ := Nat.find_spec hex
  -- Any smaller support inside that of w must give the zero vector.
  -- Otherwise it already descends, and can eliminate another coordinate of w.
  have vanish (d : ℂ ⊗[ℚ] H) (hd : d ∈ V)
      (hs : (c.repr d).support ⊂ (c.repr w).support) : d = 0 := by
    have small (y : ℂ ⊗[ℚ] H) (hy : y ∈ V)
        (hlt : (c.repr y).support ⊂ (c.repr w).support) : y ∈ S.baseChange ℂ := by
      by_contra hy'
      have hm := Nat.find_min' hex ⟨y, hy, hy', rfl⟩
      exact (not_lt_of_ge hm) (by rw [← hcard]; exact Finset.card_lt_card hlt)
    by_contra hd0
    obtain ⟨j, hj⟩ : (c.repr d).support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      exact (map_ne_zero_iff _ c.repr.injective).mpr hd0
    let a := c.repr w j / c.repr d j
    have hr : (c.repr (w - a • d)).support ⊂ (c.repr w).support := by
      refine (Finset.ssubset_iff_of_subset fun k hk => ?_).mpr ⟨j, hs.1 hj, ?_⟩
      · by_contra hk'
        have hk0 := Finsupp.notMem_support_iff.mp hk'
        have hkd : k ∉ (c.repr d).support := fun h => hk' (hs.1 h)
        have hd0' := Finsupp.notMem_support_iff.mp hkd
        exact Finsupp.mem_support_iff.mp hk (by simp [hk0, hd0'])
      · rw [Finsupp.notMem_support_iff]
        simp [a, div_mul_cancel₀ _ (Finsupp.mem_support_iff.mp hj)]
    have hsub := small _ (V.sub_mem hw (V.smul_mem a hd)) hr
    have had := (S.baseChange ℂ).smul_mem a (small d hd hs)
    exact hw' (by simpa using (S.baseChange ℂ).add_mem hsub had)
  have hw0 : w ≠ 0 := fun h0 => hw' (by rw [h0]; exact (S.baseChange ℂ).zero_mem)
  obtain ⟨i, hi⟩ : (c.repr w).support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    exact (map_ne_zero_iff _ c.repr.injective).mpr hw0
  have hwi := Finsupp.mem_support_iff.mp hi
  let u := (c.repr w i)⁻¹ • w
  have hu : u ∈ V := V.smul_mem _ hw
  have hui : c.repr u i = 1 := by simp [u, inv_mul_cancel₀ hwi]
  -- The normalized vector has rational coordinates, since subtracting
  -- a conjugate kills the pivot and cannot introduce any new coordinate.
  have hfix (σ : ℂ ≃ₐ[ℚ] ℂ) : TensorProduct.map σ.toLinearMap LinearMap.id u = u := by
    have hσ (j) : c.repr (TensorProduct.map σ.toLinearMap LinearMap.id u) j = σ (c.repr u j) :=
      (b.map_baseChange_repr σ.toLinearMap u j).symm
    apply sub_eq_zero.mp
    apply vanish _ (V.sub_mem ((hV σ u).mp hu) hu)
    refine (Finset.ssubset_iff_of_subset fun k hk => ?_).mpr ⟨i, hi, ?_⟩
    · by_contra hk'
      have hk0 : c.repr u k = 0 := by simp [u, Finsupp.notMem_support_iff.mp hk']
      exact Finsupp.mem_support_iff.mp hk (by
        rw [map_sub, Finsupp.sub_apply, hσ, hk0, map_zero, sub_zero])
    · rw [Finsupp.notMem_support_iff, map_sub, Finsupp.sub_apply,
        hσ, hui, map_one, sub_self]
  have hc (j) : ∃ q : ℚ, algebraMap ℚ ℂ q = c.repr u j := by
    apply (TauCeti.IsAlgClosed.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    exact (b.map_baseChange_repr σ.toLinearMap u j).trans
      (congrArg (fun z => c.repr z j) (hfix σ))
  choose q hq using hc
  let v := ∑ j, q j • b j
  have hv : 1 ⊗ₜ[ℚ] v = u := by
    conv_rhs => rw [← c.sum_repr u]
    simp only [v, TensorProduct.tmul_sum, TensorProduct.tmul_smul]
    apply Finset.sum_congr rfl
    intro j _
    rw [← hq j, Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
    simp only [c, Module.Basis.baseChange_apply]
  have hvS : v ∈ S := by
    show 1 ⊗ₜ[ℚ] v ∈ V
    rwa [hv]
  have huS : u ∈ S.baseChange ℂ := by
    rw [← hv, Submodule.baseChange_eq_span]
    exact Submodule.subset_span ⟨v, hvS, rfl⟩
  exact hw' (((S.baseChange ℂ).smul_mem_iff (inv_ne_zero hwi)).mp huS)

end HodgeAtoms
