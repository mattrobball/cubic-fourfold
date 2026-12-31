module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Coordinates in which a weight is the first coordinate

Integer weights `w k` with no common nontrivial kernel in `ℂˣ` give a surjective map
`ℤ^n → ℤ`. Splitting it gives coordinates `ℤ × (ℤ^r)^∨` on `ℤ^n` in which the weight is the first
coordinate, and a submonoid cut out by finitely many linear inequalities keeps this form.
-/

public section

namespace HodgeAtoms

/-- Integer weights with no common nontrivial kernel in `ℂˣ` combine to `1`. -/
private theorem exists_sum_mul_weight_eq_one {n : ℕ} (w : Fin n → ℤ)
    (hw : ∀ t : ℂˣ, (∀ k, t ^ w k = 1) → t = 1) : ∃ x : Fin n → ℤ, ∑ k, x k * w k = 1 := by
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal (Ideal.span (Set.range w))).principal
  have hdvd : ∀ k, d ∣ w k := fun k => by
    have h1 : w k ∈ Ideal.span (Set.range w) := Ideal.subset_span ⟨k, rfl⟩
    rw [hd] at h1
    exact Ideal.mem_span_singleton.1 h1
  have hunit : d.natAbs = 1 := by
    by_cases h0 : d = 0
    · have h1 : (-1 : ℂˣ) = 1 := hw _ fun k => by
        have hk : w k = 0 := zero_dvd_iff.1 (h0 ▸ hdvd k)
        rw [hk, zpow_zero]
      have h2 : (-1 : ℂ) = 1 := by simpa using congrArg Units.val h1
      norm_num at h2
    · have hm : d.natAbs ≠ 0 := Int.natAbs_ne_zero.2 h0
      have hζ := (Complex.isPrimitiveRoot_exp _ hm).isUnit_unit hm
      have h1 := hw _ fun k => (hζ.zpow_eq_one_iff_dvd (w k)).2 (Int.natAbs_dvd.2 (hdvd k))
      exact hζ.unique (IsPrimitiveRoot.one_right_iff.2 h1)
  have h1 : (1 : ℤ) ∈ Ideal.span (Set.range w) := by
    rw [hd]
    exact Ideal.mem_span_singleton.2 (Int.isUnit_iff_natAbs_eq.2 hunit).dvd
  exact Ideal.mem_span_range_iff_exists_fun.1 h1

/-- Let `w` be integer weights on `ℤ^n` with no common nontrivial kernel in `ℂˣ`, and `S` the
submonoid of `ℤ^n` cut out by finitely many linear inequalities. There are coordinates
`ℤ × (ℤ^r)^∨ ≃ ℤ^n` in which the weight is the first coordinate and `S` is cut out by finitely many
nonzero vectors `(h j, v j)` of `ℤ × ℤ^r`. -/
theorem exists_weight_coordinates {n : ℕ} (w : Fin n → ℤ)
    (hw : ∀ t : ℂˣ, (∀ k, t ^ w k = 1) → t = 1) (S : AddSubmonoid (Fin n → ℤ))
    (L : Finset (Fin n → ℤ)) (hL : ∀ x, x ∈ S ↔ ∀ l ∈ L, 0 ≤ ∑ i, l i * x i) :
    ∃ (r : ℕ) (E : ℤ × ((Fin r → ℤ) →+ ℤ) ≃+ (Fin n → ℤ)) (J : Type) (_ : Finite J) (h : J → ℤ)
      (v : J → (Fin r → ℤ)),
      (∀ p, ∑ k, E p k * w k = p.1) ∧ (∀ j, h j ≠ 0 ∨ v j ≠ 0) ∧
        ∀ p, E p ∈ S ↔ ∀ j, 0 ≤ p.1 * h j + p.2 (v j) := by
  classical
  obtain ⟨x₀, hx₀⟩ := exists_sum_mul_weight_eq_one w hw
  let f : (Fin n → ℤ) →ₗ[ℤ] ℤ := Fintype.linearCombination ℤ w
  have hf : ∀ x, f x = ∑ k, x k * w k := fun x => by
    simp [f, Fintype.linearCombination_apply]
  have hfx₀ : f x₀ = 1 := (hf x₀).trans hx₀
  obtain ⟨r, ⟨b⟩⟩ : ∃ r, Nonempty (Module.Basis (Fin r) ℤ (LinearMap.ker f)) :=
    ⟨_, ⟨Module.finBasis ℤ _⟩⟩
  let e : ((Fin r → ℤ) →+ ℤ) ≃+ LinearMap.ker f :=
    (addMonoidHomLequivInt ℤ).toAddEquiv.trans
      (((Pi.basisFun ℤ (Fin r)).constr ℤ).symm.toAddEquiv.trans b.equivFun.symm.toAddEquiv)
  have he : ∀ ψ, (e ψ : Fin n → ℤ) = ∑ k, ψ (Pi.single k 1) • (b k : Fin n → ℤ) := fun ψ => by
    change ((b.equivFun.symm fun k => ψ (Pi.basisFun ℤ (Fin r) k) : LinearMap.ker f) :
      Fin n → ℤ) = _
    rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum]
    simp [Pi.basisFun_apply]
  let E : ℤ × ((Fin r → ℤ) →+ ℤ) ≃+ (Fin n → ℤ) :=
    { toFun := fun p => p.1 • x₀ + (e p.2 : Fin n → ℤ)
      invFun := fun x => (f x, e.symm ⟨x - f x • x₀, by
        rw [LinearMap.mem_ker, map_sub, map_zsmul, hfx₀, smul_eq_mul, mul_one, sub_self]⟩)
      left_inv := fun p => by
        have h1 : f (p.1 • x₀ + (e p.2 : Fin n → ℤ)) = p.1 := by
          rw [map_add, map_zsmul, hfx₀, LinearMap.mem_ker.1 (e p.2).2, add_zero, smul_eq_mul,
            mul_one]
        refine Prod.ext h1 (e.injective ?_)
        rw [e.apply_symm_apply]
        refine Subtype.ext ?_
        change p.1 • x₀ + (e p.2 : Fin n → ℤ) - f (p.1 • x₀ + (e p.2 : Fin n → ℤ)) • x₀ = e p.2
        rw [h1, add_sub_cancel_left]
      right_inv := fun x => by
        change f x • x₀ + (e (e.symm _) : Fin n → ℤ) = x
        rw [e.apply_symm_apply]
        exact add_sub_cancel _ _
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add, add_smul]
        abel }
  let h' : (Fin n → ℤ) → ℤ := fun l => ∑ i, l i * x₀ i
  let v' : (Fin n → ℤ) → Fin r → ℤ := fun l k => ∑ i, l i * (b k : Fin n → ℤ) i
  have key : ∀ l p, ∑ i, l i * E p i = p.1 * h' l + p.2 (v' l) := fun l p => by
    have hψ : p.2 (v' l) = ∑ k, v' l k * p.2 (Pi.single k 1) := by
      conv_lhs => rw [← Finset.univ_sum_single (v' l)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← smul_eq_mul, ← map_zsmul, ← Pi.single_smul, smul_eq_mul, mul_one]
    have hE : ∀ i, E p i = p.1 * x₀ i + ∑ k, p.2 (Pi.single k 1) * (b k : Fin n → ℤ) i :=
      fun i => by
        change (p.1 • x₀ + (e p.2 : Fin n → ℤ)) i = _
        rw [he]
        simp [Finset.sum_apply]
    rw [hψ]
    simp only [hE, h', v', mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun i k => l i * (p.2 (Pi.single k 1) * (b k : Fin n → ℤ) i))]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => by ring)
      (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring)
  refine ⟨r, E, {l // l ∈ L.filter fun l => h' l ≠ 0 ∨ v' l ≠ 0}, inferInstance,
    fun j => h' j.1, fun j => v' j.1, fun p => ?_, fun j => (Finset.mem_filter.1 j.2).2,
    fun p => ?_⟩
  · rw [← hf]
    exact congrArg Prod.fst (E.symm_apply_apply p)
  · rw [hL]
    constructor
    · intro H j
      rw [← key]
      exact H _ (Finset.mem_filter.1 j.2).1
    · intro H l hl
      rw [key]
      by_cases h0 : h' l ≠ 0 ∨ v' l ≠ 0
      · exact H ⟨l, Finset.mem_filter.2 ⟨hl, h0⟩⟩
      · rw [not_or, not_not, not_not] at h0
        rw [h0.1, h0.2, mul_zero, map_zero, add_zero]

end HodgeAtoms
