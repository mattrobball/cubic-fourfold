module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.AffineAlgebra

/-!
# Recognizing an affine blow-up algebra
-/

public section

open AlgebraicGeometry

namespace HodgeAtoms

/-- Let `β : R → S` be an injective ring homomorphism, `J` an ideal of `R` and `a ∈ J`, such that
`J` generates in `S` the ideal of the nonzerodivisor `β a`. If every element of `S` becomes the image
of an element of `J ^ n` after multiplication by some `β a ^ n`, then `S` is the affine blow-up
algebra `R[J/a]`. -/
theorem exists_affineBlowUpAlgebra_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (β : R →+* S)
    (hβ : Function.Injective β) {J : Ideal R} {a : R} (ha : a ∈ J)
    (hreg : β a ∈ nonZeroDivisors S) (hJ : J.map β = Ideal.span {β a})
    (hgen : ∀ x : S, ∃ n, ∃ y ∈ J ^ n, x * β a ^ n = β y) :
    ∃ e : affineBlowUpAlgebra J a ≃+* S, ∀ p, e (algebraMap R (affineBlowUpAlgebra J a) p) = β p := by
  let δ := affineBlowUpAlgebra.lift β ha hreg hJ
  have hδ : δ.comp (algebraMap R (affineBlowUpAlgebra J a)) = β :=
    affineBlowUpAlgebra.lift_comp_algebraMap β ha hreg hJ
  have hu (n : ℕ) : IsUnit (algebraMap R (Localization.Away a) a ^ n) :=
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a).pow n
  have hinj : Function.Injective δ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨n, x, -, hx⟩ := (affineBlowUpAlgebra.mem_iff ha z.1).1 z.2
    have h1 := affineBlowUpAlgebra.mul_pow_of_comp_eq β δ hδ z x n hx
    rw [hz, zero_mul] at h1
    have h2 : x = 0 := hβ (h1.symm.trans (map_zero β).symm)
    rw [h2, map_zero] at hx
    exact Subtype.ext ((hu n).mul_left_eq_zero.1 hx)
  have hsurj : Function.Surjective δ := by
    intro s
    obtain ⟨n, y, hy, hs⟩ := hgen s
    obtain ⟨v, hv⟩ := hu n
    have hz : (algebraMap R (Localization.Away a) y * (v⁻¹ : (Localization.Away a)ˣ)) *
        algebraMap R (Localization.Away a) a ^ n = algebraMap R (Localization.Away a) y := by
      rw [← hv, mul_assoc, Units.inv_mul, mul_one]
    let z : affineBlowUpAlgebra J a := ⟨_, (affineBlowUpAlgebra.mem_iff ha _).2 ⟨n, y, hy, hz⟩⟩
    have h1 := affineBlowUpAlgebra.mul_pow_of_comp_eq β δ hδ z y n hz
    exact ⟨z, (mul_cancel_right_mem_nonZeroDivisors (pow_mem hreg n)).1 (h1.trans hs.symm)⟩
  exact ⟨RingEquiv.ofBijective δ ⟨hinj, hsurj⟩, fun p => congrArg (fun k => k p) hδ⟩

end HodgeAtoms
