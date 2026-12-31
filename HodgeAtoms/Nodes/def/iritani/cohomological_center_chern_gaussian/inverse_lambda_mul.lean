module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase
import HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian.api
import HodgeAtoms.Nodes.«def».iritani.center_gaussian_chern_evaluation.inverse_lambda_mul

public section

namespace HodgeAtoms

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

/-- The recursion of the center Gaussian under multiplication by `λ`, on the module part of a
square-zero extension. -/
private theorem centerGaussianModule_inverseLambdaMul {R M : Type} [CommRing R] [AddCommGroup M]
    [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M] [Algebra ℂ R]
    (r : ℕ) (hr : 2 ≤ r) (j : Fin (r - 1)) (u : Rˣ) (ch : Fin r → R)
    (f g : LaurentSeries M) (hg : ∀ n, g.coeff n = f.coeff (n + 1)) (m : ℤ) :
    let E := TrivSqZeroExt R M
    let incl := TrivSqZeroExt.inlHom R M
    letI : Algebra ℂ E := (incl.comp (algebraMap ℂ R)).toAlgebra
    letI : Algebra ℚ E := ((algebraMap ℂ E).comp (algebraMap ℚ ℂ)).toAlgebra
    letI : IsScalarTower ℚ ℂ E := IsScalarTower.of_algebraMap_eq' rfl
    let T (t : LaurentSeries M) (n : ℤ) : M := TrivSqZeroExt.sndHom R M
      ((centerGaussianChernEvaluation r hr j (Units.map incl.toMonoidHom u) (incl ∘ ch)
        (t.map (TrivSqZeroExt.inrHom R M))).coeff n)
    T g m = algebraMap ℂ R (lambdaPhase r j) • T f (m + 1) +
      (algebraMap ℂ R (((m : ℂ) + (r : ℂ) / 2) / ((r : ℂ) - 1)) * (u : R) +
        algebraMap ℂ R (1 / ((r : ℂ) - 1)) * ch ⟨0, by omega⟩) • T f m := by
  let E := TrivSqZeroExt R M
  let incl : R →+* E := TrivSqZeroExt.inlHom R M
  letI : Algebra ℂ E := (incl.comp (algebraMap ℂ R)).toAlgebra
  letI : Algebra ℚ E := ((algebraMap ℂ E).comp (algebraMap ℚ ℂ)).toAlgebra
  letI : IsScalarTower ℚ ℂ E := IsScalarTower.of_algebraMap_eq' rfl
  dsimp only
  have hm : g.map (TrivSqZeroExt.inrHom R M) =
      HahnSeries.single (-1) (1 : E) * f.map (TrivSqZeroExt.inrHom R M) := by
    apply HahnSeries.ext
    funext n
    have h2 := HahnSeries.coeff_single_mul_add (r := (1 : E))
      (x := f.map (TrivSqZeroExt.inrHom R M)) (a := n + 1) (b := -1)
    rw [show n + 1 + -1 = n by ring] at h2
    rw [h2, one_mul, HahnSeries.map_coeff, HahnSeries.map_coeff, hg]
  have hb (b : R) (x : E) : (incl b * x).snd = b • x.snd := by
    change (TrivSqZeroExt.inl b * x : TrivSqZeroExt R M).snd = b • x.snd
    rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
      smul_zero, add_zero]
  have h := centerGaussianChernEvaluation_inverseLambdaMul r hr j
    (Units.map incl.toMonoidHom u) (incl ∘ ch) (f.map (TrivSqZeroExt.inrHom R M)) m
  rw [← hm] at h
  have h' := congrArg TrivSqZeroExt.snd h
  have hs : algebraMap ℂ E (((m : ℂ) + (r : ℂ) / 2) / ((r : ℂ) - 1)) *
        ((Units.map incl.toMonoidHom u : Eˣ) : E) +
      algebraMap ℂ E (1 / ((r : ℂ) - 1)) * (incl ∘ ch) ⟨0, by omega⟩ =
      incl (algebraMap ℂ R (((m : ℂ) + (r : ℂ) / 2) / ((r : ℂ) - 1)) * (u : R) +
        algebraMap ℂ R (1 / ((r : ℂ) - 1)) * ch ⟨0, by omega⟩) := by
    rw [map_add, map_mul, map_mul]
    rfl
  rw [hs, TrivSqZeroExt.snd_add, hb] at h'
  refine h'.trans (congrArg₂ (· + ·) ?_ rfl)
  exact hb (algebraMap ℂ R (lambdaPhase r j)) _

set_option backward.isDefEq.respectTransparency false in
/-- Multiplying the input of the cohomological center Gaussian by `λ`. If the coefficients of `g`
are those of `f` moved by one (that is `g = λ f`, the Laurent variable being `1 / λ`), then the
coefficient of the transform of `g` at `m` is `λ_j` times the coefficient of the transform of `f`
at `m + 1`, plus `(m + r / 2) z / (r - 1)` and `c₁ / (r - 1)` times its coefficient at `m`. -/
@[blueprint "cohomological_center_chern_gaussian.inverse_lambda_mul"]
theorem cohomologicalCenterChernGaussian_inverseLambdaMul (F : Type) [TopologicalSpace F]
    (r : ℕ) (hr : 2 ≤ r) (j : Fin (r - 1))
    (ch : Fin r → Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
    (f g : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
    (hg : ∀ n, g.coeff n = f.coeff (n + 1)) (m : ℤ) :
    (cohomologicalCenterChernGaussian F r hr j ch g).coeff m =
      lambdaPhase r j • (cohomologicalCenterChernGaussian F r hr j ch f).coeff (m + 1) +
      (((m : ℂ) + (r : ℂ) / 2) / ((r : ℂ) - 1)) •
        (LaurentPolynomial.T 1 * (cohomologicalCenterChernGaussian F r hr j ch f).coeff m) +
      (1 / ((r : ℂ) - 1)) • ((ch ⟨0, by omega⟩).val *
        (cohomologicalCenterChernGaussian F r hr j ch f).coeff m) := by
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
  have h := @centerGaussianModule_inverseLambdaMul R B _ _ left right symmetric _ r hr j z ch
    f g hg m
  simp only [cohomologicalCenterChernGaussian_def, HahnSeries.map_coeff]
  refine h.trans ?_
  have hsm (a : R) (x : B) : a • x = a.val * x := rfl
  have hal (a : ℂ) (x : B) : (algebraMap ℂ R a).val * x = a • x := by
    change (algebraMap ℂ B a) * x = a • x
    exact (Algebra.smul_def a x).symm
  have hz : (z : R).val = LaurentPolynomial.T 1 := LaurentPolynomial.genericUnit_val _
  rw [hsm, hsm, Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul, hal, hz, add_mul,
    mul_assoc, mul_assoc, hal, hal, ← add_assoc]

end HodgeAtoms
