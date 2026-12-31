module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian
import HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian.api
import HodgeAtoms.Nodes.«def».iritani.center_gaussian_chern_evaluation.module_linear

public noncomputable section
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
/-- The cohomological center Gaussian is complex-linear in its Laurent input. -/
theorem cohomologicalCenterChernGaussian_linear (F : Type) [TopologicalSpace F]
    (r : ℕ) (hr : 2 ≤ r) (j : Fin (r - 1))
    (ch : Fin r → Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) :
    (∀ f g : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
      cohomologicalCenterChernGaussian F r hr j ch (f + g) =
        cohomologicalCenterChernGaussian F r hr j ch f +
        cohomologicalCenterChernGaussian F r hr j ch g) ∧
    (∀ (a : ℂ) (f : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))),
      cohomologicalCenterChernGaussian F r hr j ch (a • f) =
        a • cohomologicalCenterChernGaussian F r hr j ch f) := by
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
  have hpair {R M : Type} [CommRing R] [AddCommGroup M]
      [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M] [Algebra ℂ R]
      (u : Rˣ) (ch : Fin r → R) :
      let E := TrivSqZeroExt R M
      let incl := TrivSqZeroExt.inlHom R M
      letI : Algebra ℂ E := (incl.comp (algebraMap ℂ R)).toAlgebra
      letI : Algebra ℚ E := ((algebraMap ℂ E).comp (algebraMap ℚ ℂ)).toAlgebra
      letI : IsScalarTower ℚ ℂ E := IsScalarTower.of_algebraMap_eq' rfl
      let U := Units.map incl.toMonoidHom u
      let C := incl ∘ ch
      let F (t : LaurentSeries M) := t.map (TrivSqZeroExt.inrHom R M)
      (∀ (f g : LaurentSeries M) (m : ℤ),
        TrivSqZeroExt.sndHom R M ((centerGaussianChernEvaluation r hr j U C (F (f + g))).coeff m) =
          TrivSqZeroExt.sndHom R M ((centerGaussianChernEvaluation r hr j U C (F f)).coeff m) +
          TrivSqZeroExt.sndHom R M ((centerGaussianChernEvaluation r hr j U C (F g)).coeff m)) ∧
      (∀ (b : R) (f : LaurentSeries M) (m : ℤ),
        TrivSqZeroExt.sndHom R M ((centerGaussianChernEvaluation r hr j U C (F (b • f))).coeff m) =
          b • TrivSqZeroExt.sndHom R M ((centerGaussianChernEvaluation r hr j U C (F f)).coeff m)) := by
    let E := TrivSqZeroExt R M
    let incl := TrivSqZeroExt.inlHom R M
    letI : Algebra ℂ E := (incl.comp (algebraMap ℂ R)).toAlgebra
    letI : Algebra ℚ E := ((algebraMap ℂ E).comp (algebraMap ℚ ℂ)).toAlgebra
    letI : IsScalarTower ℚ ℂ E := IsScalarTower.of_algebraMap_eq' rfl
    have h := centerGaussianModule_linear (R := R) (M := M) r hr j
      (Units.map incl.toMonoidHom u) (incl ∘ ch)
    refine ⟨?_, ?_⟩
    · intro f g m
      have hm : (f + g).map (TrivSqZeroExt.inrHom R M) =
          f.map (TrivSqZeroExt.inrHom R M) + g.map (TrivSqZeroExt.inrHom R M) := by
        apply HahnSeries.ext
        funext n
        simp only [HahnSeries.map_coeff, HahnSeries.coeff_add, map_add]
      dsimp only
      rw [hm]
      exact h.1 (f.map (TrivSqZeroExt.inrHom R M)) (g.map (TrivSqZeroExt.inrHom R M)) m
    · intro b f m
      have hm : (b • f).map (TrivSqZeroExt.inrHom R M) =
          b • (f.map (TrivSqZeroExt.inrHom R M)) := by
        apply HahnSeries.ext
        funext n
        simp only [HahnSeries.map_coeff, HahnSeries.coeff_smul, TrivSqZeroExt.inrHom_apply]
        exact TrivSqZeroExt.inr_smul R b (f.coeff n)
      dsimp only
      rw [hm]
      exact h.2 b (f.map (TrivSqZeroExt.inrHom R M)) m
  have h := @hpair R B _ _ left right symmetric _ z ch
  constructor
  · intro f g
    apply HahnSeries.ext
    funext m
    simp only [cohomologicalCenterChernGaussian_def, HahnSeries.map_coeff, HahnSeries.coeff_add]
    exact h.1 f g m
  · intro a f
    apply HahnSeries.ext
    funext m
    simp only [cohomologicalCenterChernGaussian_def, HahnSeries.map_coeff, HahnSeries.coeff_smul]
    have compat (x : B) : (algebraMap ℂ R a) • x = a • x := by
      change (algebraMap ℂ B a) * x = a • x
      exact (Algebra.smul_def a x).symm
    have ht : (algebraMap ℂ R a) • f = a • f := by
      apply HahnSeries.ext
      funext n
      simp only [HahnSeries.coeff_smul, compat]
    have hs := h.2 (algebraMap ℂ R a) f m
    rw [ht] at hs
    simpa only [compat] using hs
end HodgeAtoms
