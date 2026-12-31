module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_riemann_primitive_11.general_period_eq_integral
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology.api

public section

open CategoryTheory AlgebraicTopology.Singular TauCeti
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- **Clause lemma.** If an integral homology class in degree `t` is, at degree
`n + 1` with `n + 1 = t`, the signed integral fundamental class of an orientation `o`,
then the Kronecker pairing of the complex de Rham comparison class of the
complexification of a closed real `(n + 1)`-form (cast to degree `t`) against the
complexification of the integral class is the complex number underlying the
`o`-integral of the form. -/
theorem kronecker_complexDeRhamComparison_cast_ofReal_mk_eq_ofReal_integralTopForm
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [CompactSpace M]
    {n t : ℕ} (h : n + 1 = t) (hE' : Module.finrank ℝ E = n + 1)
    (o : TauCeti.Manifold.Orientation 𝓘(ℝ, E) M (Fin (n + 1)))
    (η : TauCeti.closedForms 𝓘(ℝ, E) M (n + 1))
    (cZ : AlgebraicTopology.Singular.Homology ℤ (TopCat.of M) t)
    (fundC : AlgebraicTopology.Singular.Homology ℂ (TopCat.of M) t)
    (hfund : fundC = HodgeAtoms.integralToComplexHomology M t cZ)
    (hZ : (TauCeti.uliftIntHomologyIso (TopCat.of M) (n + 1)).hom
        ((o.toHomologicalOrientation hE').fundamentalClass hE') =
      ((-1 : ℤ) ^ ((n + 1) * (n + 2) / 2)) • (LinearEquiv.cast (R := ℤ)
        (M := fun k : ℕ ↦ AlgebraicTopology.Singular.Homology ℤ (TopCat.of M) k) h.symm cZ)) :
    ((TopCat.of M).singularKronecker ℂ t
      (HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E) M t
        (LinearEquiv.cast (R := ℂ) (M := TauCeti.complexDeRhamCohomology 𝓘(ℝ, E) M) h
          (TauCeti.complexDeRhamCohomology.ofReal 𝓘(ℝ, E) (n + 1)
            (TauCeti.deRhamCohomology.mk 𝓘(ℝ, E) (n + 1) η))))).hom fundC =
      ((TauCeti.integralTopForm o η.val.val : ℝ) : ℂ) := by
  cases h
  simp only [LinearEquiv.cast_refl, LinearEquiv.refl_apply] at hZ ⊢
  have hθ : (TauCeti.closedForms.ofReal 𝓘(ℝ, E) η).1 =
      TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM η.1 :=
    TauCeti.closedForms.coe_ofReal 𝓘(ℝ, E) η
  rw [hfund, TauCeti.complexDeRhamCohomology.ofReal_mk,
    HodgeAtoms.complexDeRhamComparison_period_integralToComplexHomology η
      (TauCeti.closedForms.ofReal 𝓘(ℝ, E) η) hθ cZ]
  congr 1
  have hself : ∀ z : AlgebraicTopology.Singular.Homology ℤ (TopCat.of M) (n + 1),
      ((-1 : ℤ) ^ ((n + 1) * (n + 2) / 2)) •
        (((-1 : ℤ) ^ ((n + 1) * (n + 2) / 2)) • z) = z := by
    intro z
    rw [smul_smul, ← pow_add,
      show ((n + 1) * (n + 2) / 2) + ((n + 1) * (n + 2) / 2) =
        2 * ((n + 1) * (n + 2) / 2) by ring, pow_mul]
    simp
  have hcZ : cZ = ((-1 : ℤ) ^ ((n + 1) * (n + 2) / 2)) •
      (TauCeti.uliftIntHomologyIso (TopCat.of M) (n + 1)).hom
        ((o.toHomologicalOrientation hE').fundamentalClass hE') := by
    rw [hZ]
    exact (hself cZ).symm
  calc TauCeti.closedFormHomologyPeriod η cZ
      = TauCeti.closedFormHomologyPeriod η
          (((-1 : ℤ) ^ ((n + 1) * (n + 2) / 2)) •
            (TauCeti.uliftIntHomologyIso (TopCat.of M) (n + 1)).hom
              ((o.toHomologicalOrientation hE').fundamentalClass hE')) :=
        congrArg (TauCeti.closedFormHomologyPeriod η) hcZ
    _ = ((-1 : ℤ) ^ ((n + 1) * (n + 2) / 2)) •
          TauCeti.closedFormHomologyPeriod η
            ((TauCeti.uliftIntHomologyIso (TopCat.of M) (n + 1)).hom
              ((o.toHomologicalOrientation hE').fundamentalClass hE')) :=
        map_zsmul _ _ _
    _ = TauCeti.integralTopForm o η.val.val := by
        rw [HodgeAtoms.period_fundamentalClass_eq_sign_mul_integralTopForm n hE' o η,
          zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, ← mul_assoc, ← pow_add,
          Even.neg_one_pow ⟨(n + 1) * (n + 2) / 2, rfl⟩, one_mul]

end HodgeAtoms
