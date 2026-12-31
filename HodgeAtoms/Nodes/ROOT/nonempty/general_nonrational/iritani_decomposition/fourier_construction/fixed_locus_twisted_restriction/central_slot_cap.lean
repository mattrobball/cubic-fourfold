module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_slot_weight
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_factor_word
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.cap_algebra.api

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack
set_option quotPrecheck false
local notation "Λ" => Localization (equivariantChowDenominators.{0} 1)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ

/-- Chern adjunction on a stable submodule gives Euler adjunction in list order. -/
theorem bigJFixed_central_slot_cap {R A : Type} [Ring R] [Ring A] [Algebra ℂ R]
    (f : R →+* A) (X : AffineEquivariantDMStack ℂ 1)
    (χ : ULift.{0} (Fin 1) →₀ ℤ) (z : Λˣ)
    (hz : (z : Λ) = algebraMap _ Λ (equivariantChowCharacterGenerator χ))
    (coeff : Λ →+* Laur) (hf : coeff z = LaurentPolynomial.T 1)
    {W : Finset ℤ} (hw : 0 ∉ W)
    (B : W → StackFiniteLocallyFreeModule (stackActionQuotient T X.stack X.action).X)
    (r : W → ℕ) (c : W → ℕ → R)
    (D : Submodule Λ (LocalizedEquivariantChow X))
    (test : LocalizedEquivariantChow X →+ Polynomial A →+ Laur)
    (hs : ∀ a x w, test (a • x) w = coeff a * test x w)
    (hx : ∀ x w, test x (w * Polynomial.X) = LaurentPolynomial.T 1 * test x w)
    (hadj : ∀ j i, i ≤ r j → ∀ x ∈ D, localizedEquivariantChernCap X (B j) i x ∈ D ∧
      ∀ w, test (localizedEquivariantChernCap X (B j) i x) w =
        test x (w * Polynomial.C (f (c j i))))
    (l : List W) :
    let E := fun j : W => ∑ i ∈ Finset.range (r j + 1),
      Polynomial.C ((j.val : ℂ) ^ (r j-i) • c j i) * Polynomial.X ^ (r j-i)
    let op := localizedEquivariantChowCap X
      (l.map fun j => characterWeightEulerFactor X (B j) (r j) (j.val • χ)).prod
    ∀ x ∈ D, op x ∈ D ∧ ∀ w, test (op x) w = test x (w * (l.map E).prod.map f) := by
  intro E
  let v := fun a : W => algebraMap ℚ Λ (a.val : ℚ) * (z : Λ)
  let u := fun a : W => algebraMap ℚ Λ (a.val : ℚ)⁻¹ * (↑z⁻¹ : Λ)
  have factor (a : W) (x : LocalizedEquivariantChow X) :
      localizedEquivariantChowCap X (characterWeightEulerFactor X (B a) (r a) (a.val • χ)) x =
        ∑ i ∈ Finset.range (r a + 1), v a ^ (r a - i) • localizedEquivariantChernCap X (B a) i x := by
    have hn : (a.val : ℚ) ≠ 0 := by
      exact_mod_cast (show a.val ≠ 0 from fun e => hw (e ▸ a.property))
    have hu : v a * u a = 1 := by
      unfold v u
      rw [mul_mul_mul_comm, ← map_mul, mul_inv_cancel₀ hn, map_one, Units.mul_inv, one_mul]
    have h := bigJFixed_central_factor_word X χ z hz hw B r [a]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
    rw [h, LinearMap.smul_apply, LinearMap.sum_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have he : v a ^ r a * u a ^ i = v a ^ (r a - i) := by
      have h : i ≤ r a := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      conv_lhs => lhs; rhs; rw [← Nat.sub_add_cancel h]
      rw [pow_add, mul_assoc, ← mul_pow, hu, one_pow, mul_one]
    rw [LinearMap.smul_apply, smul_smul, he]
  induction l with
  | nil =>
    intro op x h
    simp [op, localizedEquivariantChowCap_one, h]
  | cons j l ih =>
    intro op x h
    simp only [op, List.map_cons, List.prod_cons]
    rw [localizedEquivariantChowCap_mul, mul_apply_eq_comp, factor]
    obtain ⟨hm,ht⟩ := ih x h
    constructor
    · exact D.sum_mem fun i hi => D.smul_mem _ (hadj j i (Nat.le_of_lt_succ
        (Finset.mem_range.mp hi)) _ hm).1
    intro w
    let z : LocalizedEquivariantChow X →+ Laur :=
      { toFun := fun x => test x w
        map_zero' := by simp
        map_add' := by intros; simp }
    rw [Polynomial.map_mul, ← mul_assoc, ← ht]
    refine (map_sum z _ _).trans ?_
    unfold E
    rw [bigJFixed_central_slot_weight f _ (hx _)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hv : coeff (v j) = LaurentPolynomial.C (j.val : ℂ) * LaurentPolynomial.T 1 := by
      simp [v, hf]
    dsimp only [z, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [hs, map_pow, hv, (hadj j i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) _ hm).2]

end HodgeAtoms
