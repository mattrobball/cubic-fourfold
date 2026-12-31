module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.localizedBorelPullback
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.LocalizedBorelLoopCohomology
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.borelLoopPullback.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.localizedBorelPullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_support_decomposition.trivial_torsion

public noncomputable section

open scoped TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false

/-- If a localized class on `W` becomes, after multiplication by a denominator `S`, the
image of a loop polynomial `p`, and its localized pullback to a trivial-action space `Y`
along `f` vanishes, then the localized pullback of every constant loop class obtained from
a coefficient of `p` times a fixed class `a` also vanishes. -/
theorem localizedBorelPullback_C_coeff_eq_zero_of_tmul {Y W : Type} [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] [TopologicalSpace W] [MulAction ℂˣ W]
    [ContinuousSMul ℂˣ W] (f : C(Y, W)) (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y)
    (htriv : ∀ (t : ℂˣ) (y : Y), t • y = y) (Sden : MvPolynomial Bool ℂ)
    (e : LocalizedBorelLoopCohomology W ℂ) (p : BorelLoopCohomologyRing W ℂ)
    (he : (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) Sden) • e =
      (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] p)
    (a : BorelCohomologyRing W ℂ)
    (he0 : localizedBorelPullback (R := ℂ) f hf e = 0) (t : ℕ) :
    localizedBorelPullback (R := ℂ) f hf
      ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
        Polynomial.C ((p.coeff t) * a)) = 0 := by
  classical
  have hloc : ∀ q : BorelLoopCohomologyRing W ℂ,
      localizedBorelPullback (R := ℂ) f hf
        ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] q) =
        (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
          (borelLoopPullback (R := ℂ) f hf q) := by
    intro q
    rw [localizedBorelPullback_eq_lTensor f hf]
    exact LinearMap.lTensor_tmul (f := (borelLoopPullback (R := ℂ) f hf).toLinearMap) (HomogeneousParameterLocalization ℂ) (1 : HomogeneousParameterLocalization ℂ) q
  have hsmul_eq_mul : ∀ (a : HomogeneousParameterLocalization ℂ)
      (z : LocalizedBorelLoopCohomology W ℂ),
      a • z = (a ⊗ₜ[MvPolynomial Bool ℂ] (1 : BorelLoopCohomologyRing W ℂ)) * z := by
    intro a z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x m =>
      rw [TensorProduct.smul_tmul', smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    | add x y hx hy => rw [smul_add, hx, hy, mul_add]
  have hq0 : (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
      (borelLoopPullback (R := ℂ) f hf (p * Polynomial.C a)) = 0 := by
    rw [← hloc]
    calc localizedBorelPullback (R := ℂ) f hf
          ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
            (p * Polynomial.C a))
        = localizedBorelPullback (R := ℂ) f hf
            (((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] p) *
              ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
                (Polynomial.C a))) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      _ = localizedBorelPullback (R := ℂ) f hf
            ((algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) Sden) •
              (e * ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
                (Polynomial.C a)))) := by
          rw [← he, hsmul_eq_mul, hsmul_eq_mul, mul_assoc]
      _ = 0 := by
          rw [hsmul_eq_mul, map_mul, ← Algebra.TensorProduct.algebraMap_apply,
            IsScalarTower.algebraMap_apply (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology W ℂ) Sden, AlgHom.commutes,
            map_mul, he0, zero_mul, mul_zero]
  have hq0' : borelLoopPullback (R := ℂ) f hf (p * Polynomial.C a) = 0 :=
    eq_zero_of_one_tmul_eq_zero_trivial htriv _ hq0
  have hcoeff0 : borelCohomologyRingPullback (R := ℂ) f hf ((p.coeff t) * a) = 0 := by
    have h2 : (borelLoopPullback (R := ℂ) f hf (p * Polynomial.C a)).coeff t = 0 := by
      rw [hq0']; simp
    rw [borelLoopPullback_apply, Polynomial.coeff_map, Polynomial.coeff_mul_C] at h2
    exact h2
  calc localizedBorelPullback (R := ℂ) f hf
        ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
          Polynomial.C ((p.coeff t) * a))
      = (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
          Polynomial.C (borelCohomologyRingPullback (R := ℂ) f hf ((p.coeff t) * a)) := by
        rw [hloc, borelLoopPullback_apply, Polynomial.map_C]
        rfl
    _ = 0 := by rw [hcoeff0]; simp

end HodgeAtoms
