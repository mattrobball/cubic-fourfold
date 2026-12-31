module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.transform

public section
namespace HodgeAtoms

/-- Changing the character on inverse powers before the divisor transform gives
a linear operator preserving every lower bound on inverse degree. -/
theorem exists_signedDivisorTransform {H : Type*} [Ring H] [Algebra ℂ H]
    (e : LaurentPolynomial H) (a : ℂ) :
    ∃ G : LaurentSeries (LaurentPolynomial H) →ₗ[ℂ] LaurentSeries (LaurentPolynomial H),
      (∀ (f : LaurentSeries (LaurentPolynomial H)) (n : ℤ), (∀ k < n, f.coeff k = 0) → ∀ k < n, (G f).coeff k = 0) ∧
      ∀ (f g : LaurentSeries (LaurentPolynomial H)), (∀ j : ℤ, g.coeff j = a ^ j • f.coeff j) → G f = divisorTransform e g := by
  let changeSign (f : LaurentSeries (LaurentPolynomial H)) :
      LaurentSeries (LaurentPolynomial H) :=
    { coeff := fun j => a ^ j • f.coeff j
      isPWO_support' := f.isPWO_support'.mono (by
        intro j hj
        exact fun hz => hj (by
          change f.coeff j = 0 at hz
          simp [hz])) }
  have hc (f : LaurentSeries (LaurentPolynomial H)) (j : ℤ) :
      (changeSign f).coeff j = a ^ j • f.coeff j := rfl
  have hadd (f g : LaurentSeries (LaurentPolynomial H)) :
      changeSign (f + g) = changeSign f + changeSign g := by
    apply HahnSeries.ext
    funext j
    rw [hc, HahnSeries.coeff_add, HahnSeries.coeff_add, hc, hc, smul_add]
  have hscale (c : ℂ) (f : LaurentSeries (LaurentPolynomial H)) :
      changeSign (c • f) = c • changeSign f := by
    apply HahnSeries.ext
    funext j
    rw [hc, HahnSeries.coeff_smul, HahnSeries.coeff_smul, hc, smul_comm]
  have hlinear (c : ℂ) (f : LaurentSeries (LaurentPolynomial H)) :
      divisorTransform e (c • f) = c • divisorTransform e f := by
    have hb : ∀ j < f.order, (c • f).coeff j = 0 := by
      intro j hj
      rw [HahnSeries.coeff_smul, HahnSeries.coeff_eq_zero_of_lt_order hj, smul_zero]
    apply HahnSeries.ext
    funext i
    rw [divisorTransform_coeff_from e _ hb i, HahnSeries.coeff_smul,
      divisorTransform_coeff, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [HahnSeries.coeff_smul, mul_smul_comm]
  let G : LaurentSeries (LaurentPolynomial H) →ₗ[ℂ] LaurentSeries (LaurentPolynomial H) :=
    { toFun := fun f => divisorTransform e (changeSign f)
      map_add' := fun f g => by rw [hadd, divisorTransform_add]
      map_smul' := fun c f => by rw [hscale, hlinear]; rfl }
  refine ⟨G, ?_, ?_⟩
  · intro f n h k hk
    have hb : ∀ j < n, (changeSign f).coeff j = 0 := by
      intro j hj
      rw [hc, h j hj, smul_zero]
    change (divisorTransform e (changeSign f)).coeff k = 0
    rw [divisorTransform_coeff_from e _ hb, Finset.Icc_eq_empty (not_le.mpr hk), Finset.sum_empty]
  · intro f g h
    have he : g = changeSign f := HahnSeries.ext (funext h)
    rw [he]
    rfl

end HodgeAtoms
