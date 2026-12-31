module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.analytic_cartier_multiplicity_length
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.empty_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.analytic_divisor_of_effective_cartier
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import Mathlib.Data.Finsupp.Interval
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Let `C` be a smooth connected projective curve over `ℂ` and `D` an effective Cartier divisor,
represented by its native effective Cartier ideal sheaf `I`. The line bundle `O_C(D)` is the
internal-Hom dual of the ideal line bundle supplied by `hD.toInvertibleSheaf`. Its analytification
is the existing algebraic line-bundle first Chern class on `ComplexPoint C`, evaluated against the
integral complex-oriented fundamental class. The result is the degree of the finite effective
analytic divisor whose coefficients are the vanishing orders of the analytified local equations;
that degree equals `dim_ℂ Γ(D, O_D)`. In particular the degree is zero for the empty divisor
(`I = ⊤`). -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree"]
theorem effectiveDivisorChernDegree
    (C : Over (Spec ↧ℂ)) [SmoothOfRelativeDimension 1 C.hom]
    [IsProjective C.hom] [ConnectedSpace C.left]
    (I : C.left.IdealSheafData) (hI : I.IsEffectiveCartierIdeal) :
    letI : SecondCountableTopology (ComplexPoint C) :=
      generalAnalyticLineBundle_finite_type_second_countable C
    let hCartier : I.IsEffectiveCartier :=
      (I.isEffectiveCartier_iff).2 (fun x => by
        obtain ⟨U, hx, g, hg, hIg⟩ := hI x
        refine ⟨U, hx, g, ?_, hIg⟩
        rw [isSMulRegular_iff_right_eq_zero_of_smul]
        intro y hy
        exact (mem_nonZeroDivisors_iff.mp hg).1 y (by simpa [smul_eq_mul] using hy))
    letI : Algebra ℂ Γ(I.subscheme, ⊤) :=
      (((Scheme.ΓSpecIso (.of ℂ)).inv ≫
        (I.subschemeι ≫ C.hom).appTop).hom).toAlgebra
    let D := analyticDivisorOfEffectiveCartier C I hI
    let c : AlgebraicTopology.Singular.Homology ℤ (TopCat.of (ComplexPoint C)) 2 :=
      Classical.choose (ExistsUnique.exists (integral_complex_fundamental_class 1 C))
    let X := TopCat.of (ComplexPoint C)
    let a := algebraicLineBundleFirstChernClass C 1 (hCartier.toInvertibleSheaf.dual)
    let evaluation := (X.singularKronecker ℤ 2 ((cochainModelComparison ℤ X 2).hom a)).hom c
    (evaluation =
        TauCeti.AlgebraicGeometry.WeilDivisor.degree D.val ∧
      TauCeti.AlgebraicGeometry.WeilDivisor.degree D.val =
        (Module.finrank ℂ Γ(I.subscheme, ⊤) : ℤ)) ∧
      (I = ⊤ → TauCeti.AlgebraicGeometry.WeilDivisor.degree D.val = 0) := by
  letI : SecondCountableTopology (ComplexPoint C) :=
    generalAnalyticLineBundle_finite_type_second_countable C
  let hCartier : I.IsEffectiveCartier :=
    (I.isEffectiveCartier_iff).2 (fun x => by
      obtain ⟨U, hx, g, hg, hIg⟩ := hI x
      refine ⟨U, hx, g, ?_, hIg⟩
      rw [isSMulRegular_iff_right_eq_zero_of_smul]
      intro y hy
      exact (mem_nonZeroDivisors_iff.mp hg).1 y (by simpa [smul_eq_mul] using hy))
  letI : Algebra ℂ Γ(I.subscheme, ⊤) :=
    (((Scheme.ΓSpecIso (.of ℂ)).inv ≫
      (I.subschemeι ≫ C.hom).appTop).hom).toAlgebra
  let D := analyticDivisorOfEffectiveCartier C I hI
  let c : AlgebraicTopology.Singular.Homology ℤ (TopCat.of (ComplexPoint C)) 2 :=
    Classical.choose (ExistsUnique.exists (integral_complex_fundamental_class 1 C))
  let X := TopCat.of (ComplexPoint C)
  let a := algebraicLineBundleFirstChernClass C 1 (hCartier.toInvertibleSheaf.dual)
  let evaluation := (X.singularKronecker ℤ 2 ((cochainModelComparison ℤ X 2).hom a)).hom c
  have hPair := effectiveDivisorC1Pairing C I hI
  have hLength : TauCeti.AlgebraicGeometry.WeilDivisor.degree D.val =
      (Module.finrank ℂ Γ(I.subscheme, ⊤) : ℤ) := by
    exact analyticCartierMultiplicityLength C I hI
  refine ⟨⟨hPair, hLength⟩, ?_⟩
  intro hEmpty
  exact effectiveDivisorEmptyDegree C I hI hEmpty

end HodgeAtoms
