module

public import HodgeAtoms.Nodes.«def».iritani.master_center_chern_gaussian
public import Mathlib.RingTheory.LaurentSeries
import HodgeAtoms.Nodes.«def».iritani.master_center_chern_gaussian.api
import HodgeAtoms.Nodes.«def».iritani.center_substitution.gaussian_through

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- An operator on Laurent series that commutes with finite sums, coefficient by coefficient, is linear. -/
theorem exists_linearMap_of_sum_through {A : Type} [Ring A] [Algebra ℂ A]
    (T : LaurentSeries A → LaurentSeries A)
    (hT : ∀ (f : LaurentSeries A) (s : Finset (Fin 2)) (c : Fin 2 → ℂ) (g : Fin 2 → LaurentSeries A)
      (q : ℤ), (∀ k ≤ q, f.coeff k = ∑ i ∈ s, c i • (g i).coeff k) →
        (T f).coeff q = ∑ i ∈ s, c i • (T (g i)).coeff q) :
    ∃ G : LaurentSeries A →ₗ[ℂ] LaurentSeries A, ∀ f, G f = T f := by
  refine ⟨{ toFun := T, map_add' := fun f g => ?_, map_smul' := fun c f => ?_ }, fun _ => rfl⟩
  · refine HahnSeries.ext (funext fun q => ?_)
    have h := hT (f + g) Finset.univ (fun _ => 1) ![f, g] q fun k _ => by
      simp [Fin.sum_univ_two]
    simpa [Fin.sum_univ_two] using h
  · refine HahnSeries.ext (funext fun q => ?_)
    have h := hT (c • f) {0} (fun _ => c) (fun _ => f) q fun k _ => by simp
    simpa using h

/-- The normalized stationary operator at the center is linear and keeps the filtration by powers of
`1/λ`. -/
theorem exists_masterCenterChernGaussian_linear
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (j : Fin (r - 1)) :
    let H := OrdinaryCohomologyRing
      (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ
    ∃ G : LaurentSeries (LaurentPolynomial H) →ₗ[ℂ] LaurentSeries (LaurentPolynomial H),
      (∀ f, G f = masterCenterChernGaussian X I r hr codimension j f) ∧
      ∀ (f : LaurentSeries (LaurentPolynomial H)) (n : ℤ), (∀ k < n, f.coeff k = 0) →
        ∀ k < n, (G f).coeff k = 0 := by
  intro H
  obtain ⟨G, hG⟩ := exists_linearMap_of_sum_through
    (masterCenterChernGaussian X I r hr codimension j) (by
      intro f s c g q h
      simp only [masterCenterChernGaussian_def]
      exact cohomologicalCenterChernGaussian_sum_through _ r hr j _ f s c g q h)
  refine ⟨G, hG, fun f n h k hk => ?_⟩
  rw [hG, masterCenterChernGaussian_def]
  exact cohomologicalCenterChernGaussian_filtration _ r hr j _ f n h k hk

end HodgeAtoms
