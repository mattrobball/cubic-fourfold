module

public import HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian
import HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian.api
import HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian.linear
import HodgeAtoms.Nodes.«def».iritani.center_gaussian_chern_evaluation.additive

public noncomputable section

namespace HodgeAtoms

/-- The Gaussian on the module part of a square-zero extension preserves every
integral lower bound on the order. -/
private theorem centerGaussianModule_filtration {R M : Type} [CommRing R] [AddCommGroup M]
    [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M] [Algebra ℂ R]
    (r : ℕ) (hr : 2 ≤ r) (j : Fin (r - 1)) (u : Rˣ) (ch : Fin r → R)
    (f : LaurentSeries M) (n : ℤ) (hf : ∀ k < n, f.coeff k = 0) :
    let E := TrivSqZeroExt R M
    let incl := TrivSqZeroExt.inlHom R M
    letI : Algebra ℂ E := (incl.comp (algebraMap ℂ R)).toAlgebra
    letI : Algebra ℚ E := ((algebraMap ℂ E).comp (algebraMap ℚ ℂ)).toAlgebra
    letI : IsScalarTower ℚ ℂ E := IsScalarTower.of_algebraMap_eq' rfl
    ∀ k < n, TrivSqZeroExt.sndHom R M
      ((centerGaussianChernEvaluation r hr j (Units.map incl.toMonoidHom u) (incl ∘ ch)
        (f.map (TrivSqZeroExt.inrHom R M))).coeff k) = 0 := by
  let E := TrivSqZeroExt R M
  let incl : R →+* E := TrivSqZeroExt.inlHom R M
  letI : Algebra ℂ E := (incl.comp (algebraMap ℂ R)).toAlgebra
  letI : Algebra ℚ E := ((algebraMap ℂ E).comp (algebraMap ℚ ℂ)).toAlgebra
  letI : IsScalarTower ℚ ℂ E := IsScalarTower.of_algebraMap_eq' rfl
  dsimp only
  have h0 : ∀ k < n, (f.map (TrivSqZeroExt.inrHom R M)).coeff k = (0 : E) := fun k hk => by
    rw [HahnSeries.map_coeff, hf k hk, map_zero]
  obtain ⟨G, hG, -, hfil⟩ := exists_centerGaussianChernEvaluation_addMonoidHom r hr j
    (Units.map incl.toMonoidHom u) (incl ∘ ch)
  intro k hk
  have h1 := hfil _ n h0 k hk
  rw [hG] at h1
  exact (congrArg (TrivSqZeroExt.sndHom R M) h1).trans (map_zero _)

set_option backward.isDefEq.respectTransparency false in
/-- The center Gaussian preserves every integral lower bound on the input order. -/
theorem cohomologicalCenterChernGaussian_filtration (F : Type) [TopologicalSpace F]
    (r : ℕ) (hr : 2 ≤ r) (j : Fin (r - 1))
    (ch : Fin r → Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
    (f : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
    (n : ℤ) (hf : ∀ k < n, f.coeff k = 0) :
    ∀ k < n, (cohomologicalCenterChernGaussian F r hr j ch f).coeff k = 0 := by
  let B := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
  let R := ↥(Subalgebra.center ℂ B)
  let scalar : R →+* B := (Subalgebra.center ℂ B).val.toRingHom
  letI left : Module R B := Module.compHom B scalar
  letI right : Module Rᵐᵒᵖ B :=
    Module.compHom B (scalar.comp (RingEquiv.toOpposite R).symm.toRingHom)
  letI symmetric : @IsCentralScalar R B left.toSMul right.toSMul := ⟨fun _ _ => rfl⟩
  let u : Bˣ := LaurentPolynomial.genericUnit (OrdinaryCohomologyRing F ℂ)
  let z : Rˣ :=
    ⟨⟨(u : B), Subalgebra.mem_center_iff.mpr fun b => by
        rw [LaurentPolynomial.genericUnit_val]
        exact (LaurentPolynomial.commute_T 1 b).eq.symm⟩,
     ⟨(↑u⁻¹ : B), Subalgebra.mem_center_iff.mpr fun b => by
        rw [LaurentPolynomial.genericUnit_inv]
        exact (LaurentPolynomial.commute_T (-1) b).eq.symm⟩,
     Subtype.ext u.val_inv, Subtype.ext u.inv_val⟩
  have h := @centerGaussianModule_filtration R B _ _ left right symmetric _ r hr j z ch f n hf
  simp only [cohomologicalCenterChernGaussian_def, HahnSeries.map_coeff]
  exact h

/-- To substitute into a coefficient of the Gaussian, a finite linear
combination need only agree with the input through that order. -/
theorem cohomologicalCenterChernGaussian_sum_through (F : Type) [TopologicalSpace F]
    (r : ℕ) (hr : 2 ≤ r) (j : Fin (r - 1))
    (ch : Fin r → Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
    (f : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
    {I : Type*} (s : Finset I) (c : I → ℂ)
    (g : I → LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
    (q : ℤ) (h : ∀ k ≤ q, f.coeff k = ∑ i ∈ s, c i • (g i).coeff k) :
    (cohomologicalCenterChernGaussian F r hr j ch f).coeff q =
      ∑ i ∈ s, c i • (cohomologicalCenterChernGaussian F r hr j ch (g i)).coeff q := by
  let A := LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))
  obtain ⟨ha, hs⟩ := cohomologicalCenterChernGaussian_linear F r hr j ch
  let L : A →ₗ[ℂ] A :=
    { toFun := cohomologicalCenterChernGaussian F r hr j ch
      map_add' := ha
      map_smul' := hs }
  have h0 : ∀ k < q + 1, (f - ∑ i ∈ s, c i • g i).coeff k = 0 := by
    intro k hk
    simp only [HahnSeries.coeff_sub, HahnSeries.coeff_sum, HahnSeries.coeff_smul,
      h k (by omega), sub_self]
  have he : (L (f - ∑ i ∈ s, c i • g i)).coeff q = 0 :=
    cohomologicalCenterChernGaussian_filtration F r hr j ch _ (q + 1) h0 q (by omega)
  have e1 : L (f - ∑ i ∈ s, c i • g i) = L f - ∑ i ∈ s, c i • L (g i) :=
    (map_sub L _ _).trans (congrArg _ ((map_sum L _ s).trans
      (Finset.sum_congr rfl fun i _ => map_smul L (c i) (g i))))
  rw [e1, HahnSeries.coeff_sub, HahnSeries.coeff_sum, sub_eq_zero] at he
  exact he

end HodgeAtoms
