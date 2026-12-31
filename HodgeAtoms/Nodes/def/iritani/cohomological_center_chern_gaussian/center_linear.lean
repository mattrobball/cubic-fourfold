module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian
import HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian.api
import HodgeAtoms.Nodes.«def».iritani.center_gaussian_chern_evaluation.module_linear

public section

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- The cohomological center Gaussian is linear over the central Laurent polynomials: multiplying
every coefficient of the input by a central element `b` multiplies every coefficient of the
transform by `b`. -/
@[blueprint "cohomological_center_chern_gaussian.center_linear"]
theorem cohomologicalCenterChernGaussian_center_mul (F : Type) [TopologicalSpace F]
    (r : ℕ) (hr : 2 ≤ r) (j : Fin (r - 1))
    (ch : Fin r → Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
    (b : Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
    (f g : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
    (hg : ∀ n, g.coeff n = b.val * f.coeff n) (m : ℤ) :
    (cohomologicalCenterChernGaussian F r hr j ch g).coeff m =
      b.val * (cohomologicalCenterChernGaussian F r hr j ch f).coeff m := by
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
  have hmod {R M : Type} [CommRing R] [AddCommGroup M]
      [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M] [Algebra ℂ R]
      (u : Rˣ) (ch : Fin r → R) (b : R) (f g : LaurentSeries M)
      (hg : ∀ n, g.coeff n = b • f.coeff n) (m : ℤ) :
      let E := TrivSqZeroExt R M
      let incl := TrivSqZeroExt.inlHom R M
      letI : Algebra ℂ E := (incl.comp (algebraMap ℂ R)).toAlgebra
      letI : Algebra ℚ E := ((algebraMap ℂ E).comp (algebraMap ℚ ℂ)).toAlgebra
      letI : IsScalarTower ℚ ℂ E := IsScalarTower.of_algebraMap_eq' rfl
      let T (t : LaurentSeries M) (n : ℤ) : M := TrivSqZeroExt.sndHom R M
        ((centerGaussianChernEvaluation r hr j (Units.map incl.toMonoidHom u) (incl ∘ ch)
          (t.map (TrivSqZeroExt.inrHom R M))).coeff n)
      T g m = b • T f m := by
    let E := TrivSqZeroExt R M
    let incl := TrivSqZeroExt.inlHom R M
    letI : Algebra ℂ E := (incl.comp (algebraMap ℂ R)).toAlgebra
    letI : Algebra ℚ E := ((algebraMap ℂ E).comp (algebraMap ℚ ℂ)).toAlgebra
    letI : IsScalarTower ℚ ℂ E := IsScalarTower.of_algebraMap_eq' rfl
    have h := (centerGaussianModule_linear (R := R) (M := M) r hr j
      (Units.map incl.toMonoidHom u) (incl ∘ ch)).2 b (f.map (TrivSqZeroExt.inrHom R M)) m
    have hm : g.map (TrivSqZeroExt.inrHom R M) = b • (f.map (TrivSqZeroExt.inrHom R M)) := by
      apply HahnSeries.ext
      funext n
      simp only [HahnSeries.map_coeff, HahnSeries.coeff_smul, TrivSqZeroExt.inrHom_apply, hg]
      exact TrivSqZeroExt.inr_smul R b (f.coeff n)
    dsimp only
    rw [hm]
    exact h
  have h := @hmod R B _ _ left right symmetric _ z ch b f g hg m
  simp only [cohomologicalCenterChernGaussian_def, HahnSeries.map_coeff]
  exact h

end HodgeAtoms
