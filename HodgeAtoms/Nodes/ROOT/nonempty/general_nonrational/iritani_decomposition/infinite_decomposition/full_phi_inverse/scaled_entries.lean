module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.full_phi_inverse.laurent_plus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.full_phi_inverse.scales
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.laurent_ext

public section

namespace HodgeAtoms

open BlowupCoefficientRings

set_option autoImplicit false

/-- The coefficients of a complex scalar in the blowup Laurent completion. -/
theorem blowupCoefficient_algebraMap (r : ℤ) (v : ℂ) (j : ℕ) (k : ℤ) :
    (blowupLaurent ℂ r).presentation.coefficient j k
      (algebraMap ℂ (blowupLaurent ℂ r).carrier v) = if j = 0 ∧ k = 0 then v else 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, laurentCoefficient_one, smul_eq_mul, mul_ite,
    mul_one, mul_zero]

/-- Multiplication by the monomial `v a^k` shifts the coefficients by `k` and multiplies them
by `v`. -/
theorem blowupCoefficient_monomial_mul (r : ℤ) (v : ℂ) (j : ℕ) (k l : ℤ)
    (x : (blowupLaurent ℂ r).carrier) :
    (blowupLaurent ℂ r).presentation.coefficient j l (blowupMonomial r v k * x) =
      v * (blowupLaurent ℂ r).presentation.coefficient j (l - k) x := by
  have h : blowupMonomial r v k = v • blowupMonomial r 1 k := by
    have h1 := blowupMonomial_mul r v 1 0 k
    rw [mul_one, zero_add] at h1
    have h2 : blowupMonomial r v 0 = v • (1 : (blowupLaurent ℂ r).carrier) := by
      refine laurent_eq_of_coefficient (blowupLaurent ℂ r) _ _ fun z m => ?_
      rw [blowupCoefficient_monomial, map_smul, laurentCoefficient_one, smul_eq_mul, mul_ite,
        mul_one, mul_zero]
    rw [← h1, h2, smul_mul_assoc, one_mul]
  rw [h, smul_mul_assoc, map_smul, blowupCoefficient_monomial_one_mul, smul_eq_mul]

/-- The entries of the reduced base and center matrix after division by the scales `S`, `T` agree
with the leading matrix below the bounds of the remainder terms, if the entries `m` of the
unscaled matrix have the leading values and bounds of the initial Fourier columns. -/
theorem scaled_entries (r : ℤ) {n : ℕ} {IX IZ : Type*} [DecidableEq IX] [DecidableEq IZ]
    (amp st : ℤ) (q a : Fin n → ℂ) (hq : ∀ j, q j ≠ 0) (lam ph : Fin n → Fin n → ℂ)
    (hph : ∀ j l, lam j l * a l = ph j l) (D : IZ → IX → ℂ)
    (S T : IX ⊕ (Fin n × IZ) → (blowupLaurent ℂ r).carrier)
    (hSX : ∀ x, S (.inl x) = 1)
    (hSZ : ∀ l m, S (.inr (l, m)) = blowupMonomial r (a l) (st * ((l.val : ℤ) + 1)))
    (hTX : ∀ x, T (.inl x) = 1)
    (hTZ : ∀ j w, T (.inr (j, w)) = blowupMonomial r (q j) amp)
    (m L : IX ⊕ (Fin n × IZ) → IX ⊕ (Fin n × IZ) → (blowupLaurent ℂ r).carrier)
    (hXX : ∀ x y z k, k < st * (r - 1) →
      (blowupLaurent ℂ r).presentation.coefficient z k (m (.inl x) (.inl y)) =
        if z = 0 ∧ k = 0 then (if x = y then 1 else 0) else 0)
    (hXZ : ∀ x l w z k, k < st * (r - 1) →
      (blowupLaurent ℂ r).presentation.coefficient z k (m (.inl x) (.inr (l, w))) = 0)
    (hZX : ∀ j w x z k, k < amp + st →
      (blowupLaurent ℂ r).presentation.coefficient z k (m (.inr (j, w)) (.inl x)) =
        if z = 0 ∧ k = amp then q j * D w x else 0)
    (hZZ : ∀ j w l v z k, k < amp - st * ((l.val : ℤ) + 1) + st →
      (blowupLaurent ℂ r).presentation.coefficient z k (m (.inr (j, w)) (.inr (l, v))) =
        if z = 0 ∧ k = amp - st * ((l.val : ℤ) + 1) then
          q j * lam j l * (if w = v then 1 else 0) else 0)
    (hLXX : ∀ x y, L (.inl x) (.inl y) = if x = y then 1 else 0)
    (hLXZ : ∀ x v, L (.inl x) (.inr v) = 0)
    (hLZX : ∀ j w x, L (.inr (j, w)) (.inl x) = algebraMap ℂ _ (D w x))
    (hLZZ : ∀ j w l v, L (.inr (j, w)) (.inr (l, v)) =
      if w = v then algebraMap ℂ _ (ph j l) else 0) :
    (∀ x y z k, k < st * (r - 1) → (blowupLaurent ℂ r).presentation.coefficient z k
      (S (.inl y) * m (.inl x) (.inl y) * Ring.inverse (T (.inl x)) - L (.inl x) (.inl y)) = 0) ∧
    (∀ x l v z k, k < st * (r + l.val) → (blowupLaurent ℂ r).presentation.coefficient z k
      (S (.inr (l, v)) * m (.inl x) (.inr (l, v)) * Ring.inverse (T (.inl x)) -
        L (.inl x) (.inr (l, v))) = 0) ∧
    (∀ j w x z k, k < st → (blowupLaurent ℂ r).presentation.coefficient z k
      (S (.inl x) * m (.inr (j, w)) (.inl x) * Ring.inverse (T (.inr (j, w))) -
        L (.inr (j, w)) (.inl x)) = 0) ∧
    ∀ j w l v z k, k < st → (blowupLaurent ℂ r).presentation.coefficient z k
      (S (.inr (l, v)) * m (.inr (j, w)) (.inr (l, v)) * Ring.inverse (T (.inr (j, w))) -
        L (.inr (j, w)) (.inr (l, v))) = 0 := by
  refine ⟨fun x y z k hk => ?_, fun x l v z k hk => ?_, fun j w x z k hk => ?_,
    fun j w l v z k hk => ?_⟩
  · rw [hSX, hTX, Ring.inverse_one, one_mul, mul_one, map_sub, hXX x y z k hk, hLXX]
    by_cases hxy : x = y
    · rw [ite_eq_left hxy, ite_eq_left hxy, laurentCoefficient_one, sub_self]
    · rw [ite_eq_right hxy, ite_eq_right hxy, map_zero, ite_self, sub_self]
  · rw [hSZ, hTX, Ring.inverse_one, mul_one, map_sub, blowupCoefficient_monomial_mul, hLXZ,
      map_zero, hXZ x l v z _ (by linarith), mul_zero, sub_self]
  · rw [hSX, hTZ, one_mul, ring_inverse_blowupMonomial r (hq j), mul_comm, map_sub,
      blowupCoefficient_monomial_mul, hLZX, blowupCoefficient_algebraMap,
      hZX j w x z _ (by linarith)]
    by_cases h : z = 0 ∧ k = 0
    · rw [ite_eq_left h, ite_eq_left ⟨h.1, by rw [h.2]; ring⟩, ← mul_assoc,
        inv_mul_cancel₀ (hq j), one_mul, sub_self]
    · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.1, by linarith [h'.2]⟩, mul_zero, sub_self]
  · rw [hSZ, hTZ, ring_inverse_blowupMonomial r (hq j), mul_comm, map_sub,
      blowupCoefficient_monomial_mul, blowupCoefficient_monomial_mul, hLZZ,
      hZZ j w l v z _ (by linarith)]
    by_cases hw : w = v
    · rw [ite_eq_left hw, ite_eq_left hw, blowupCoefficient_algebraMap, mul_one]
      by_cases h : z = 0 ∧ k = 0
      · rw [ite_eq_left h, ite_eq_left ⟨h.1, by rw [h.2]; ring⟩, ← hph j l]
        field_simp [hq j]
        ring
      · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.1, by linarith [h'.2]⟩, mul_zero,
          mul_zero, sub_self]
    · rw [ite_eq_right hw, ite_eq_right hw, mul_zero, ite_self, mul_zero, mul_zero, map_zero,
        sub_self]

end HodgeAtoms
