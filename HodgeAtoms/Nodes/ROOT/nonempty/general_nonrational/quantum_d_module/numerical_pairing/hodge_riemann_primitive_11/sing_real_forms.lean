module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.api
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients
import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.comparison_wedge_cup
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic

public section

open CategoryTheory ContinuousAlternatingMap
open scoped Manifold ContDiff

namespace HodgeAtoms

section RealForms

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]

/-- A complex-valued smooth form whose values are real is the complexification of its
real part. -/
theorem smoothForm_eq_mapCoeff_ofRealCLM_mapCoeff_reCLM {q : ℕ}
    (φ : TauCeti.SmoothForm I M ℂ q)
    (hφ : ∀ (y : M) (v : Fin q → TangentSpace I y), (φ.1 y v).im = 0) :
    φ = TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM
      (TauCeti.SmoothForm.mapCoeff Complex.reCLM φ) := by
  ext y v
  simp only [TauCeti.SmoothForm.coe_mapCoeff, TauCeti.RoughForm.mapCoeff_apply]
  exact Complex.ext (by simp) (by simp [hφ y v])

/-- The paired wedge, with complex multiplication, of two closed complex-valued smooth
forms is a closed complex-valued smooth form. -/
theorem smoothForm_wedgeWith_mul_mem_complexClosedForms {p q : ℕ}
    {φ : TauCeti.SmoothForm I M ℂ p} {ψ : TauCeti.SmoothForm I M ℂ q}
    (hφ : φ ∈ TauCeti.complexClosedForms I M p)
    (hψ : ψ ∈ TauCeti.complexClosedForms I M q) :
    TauCeti.SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) φ ψ ∈
      TauCeti.complexClosedForms I M (p + q) := by
  have hα := (TauCeti.mem_complexClosedForms I φ).mp hφ
  have hβ := (TauCeti.mem_complexClosedForms I ψ).mp hψ
  rw [TauCeti.mem_complexClosedForms, TauCeti.SmoothForm.mextDerivₗ_wedgeWith, hα, hβ]
  simp only [_root_.map_zero, LinearMap.zero_apply, smul_zero, add_zero]

/-- Complexifying a wedge of real smooth forms is the wedge of the complexifications. -/
theorem smoothForm_mapCoeff_ofRealCLM_wedge {p q : ℕ}
    (φ : TauCeti.SmoothForm I M ℝ p) (ψ : TauCeti.SmoothForm I M ℝ q) :
    TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM (TauCeti.SmoothForm.wedge φ ψ) =
      TauCeti.SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
        (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM φ)
        (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM ψ) := by
  ext y v
  simp [TauCeti.SmoothForm.coe_mapCoeff, TauCeti.RoughForm.mapCoeff_apply,
    TauCeti.SmoothForm.wedge_def, TauCeti.SmoothForm.coe_wedgeWith,
    TauCeti.RoughForm.wedgeWith_apply,
    Complex.ofReal_sum, Complex.ofReal_mul, ContinuousLinearMap.mul_apply']
  refine Or.inl (Finset.sum_congr rfl fun σ _ => ?_)
  simp [Units.smul_def, Complex.ofReal_mul]

/-- The value of a wedge of real smooth forms is the paired wedge of the values. -/
theorem smoothForm_wedge_apply_eq_pairedWedge {p q : ℕ}
    (φ : TauCeti.SmoothForm I M ℝ p) (ψ : TauCeti.SmoothForm I M ℝ q) (y : M) :
    (TauCeti.SmoothForm.wedge φ ψ).1 y =
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (φ.1 y) (ψ.1 y) := by
  ext v
  rw [TauCeti.SmoothForm.wedge_def, TauCeti.SmoothForm.coe_wedgeWith,
    TauCeti.RoughForm.wedgeWith_apply, ContinuousAlternatingMap.pairedWedge_apply]

/-- The complex de Rham class of a closed complex form with real values is the
complexification of the class of its real part. -/
theorem complexDeRhamCohomology_mk_eq_ofReal_re {q : ℕ}
    (αc : TauCeti.complexClosedForms I M q)
    (hα : ∀ (y : M) (v : Fin q → TangentSpace I y), (αc.1.1 y v).im = 0) :
    TauCeti.complexDeRhamCohomology.mk I q αc =
      TauCeti.complexDeRhamCohomology.ofReal I q
        (TauCeti.deRhamCohomology.mk I q (TauCeti.complexClosedForms.re I αc)) := by
  rw [TauCeti.complexDeRhamCohomology.ofReal_mk]
  congr 1
  apply Subtype.ext
  rw [TauCeti.closedForms.coe_ofReal, TauCeti.complexClosedForms.coe_re]
  exact smoothForm_eq_mapCoeff_ofRealCLM_mapCoeff_reCLM αc.1 hα

/-- The complex de Rham class of a wedge of closed complex forms with real values is the
complexification of the class of the wedge of their real parts. -/
theorem complexDeRhamCohomology_mk_wedge_eq_ofReal_re_wedge {p q : ℕ}
    (αc : TauCeti.complexClosedForms I M p) (βc : TauCeti.complexClosedForms I M q)
    (hα : ∀ (y : M) (v : Fin p → TangentSpace I y), (αc.1.1 y v).im = 0)
    (hβ : ∀ (y : M) (v : Fin q → TangentSpace I y), (βc.1.1 y v).im = 0) :
    TauCeti.complexDeRhamCohomology.mk I (p + q)
        ⟨TauCeti.SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) αc.1 βc.1,
          smoothForm_wedgeWith_mul_mem_complexClosedForms αc.2 βc.2⟩ =
      TauCeti.complexDeRhamCohomology.ofReal I (p + q)
        (TauCeti.deRhamCohomology.mk I (p + q)
          ⟨TauCeti.SmoothForm.wedge (TauCeti.complexClosedForms.re I αc).1
              (TauCeti.complexClosedForms.re I βc).1,
            TauCeti.SmoothForm.wedge_mem_closedForms
              (TauCeti.complexClosedForms.re I αc).2
              (TauCeti.complexClosedForms.re I βc).2⟩) := by
  rw [TauCeti.complexDeRhamCohomology.ofReal_mk]
  congr 1
  apply Subtype.ext
  rw [TauCeti.closedForms.coe_ofReal, smoothForm_mapCoeff_ofRealCLM_wedge,
    TauCeti.complexClosedForms.coe_re, TauCeti.complexClosedForms.coe_re,
    ← smoothForm_eq_mapCoeff_ofRealCLM_mapCoeff_reCLM αc.1 hα,
    ← smoothForm_eq_mapCoeff_ofRealCLM_mapCoeff_reCLM βc.1 hβ]

end RealForms

section WedgeCup

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]

/-- The complex de Rham comparison class of the paired wedge of a closed complex form
with itself is the singular cup product of its comparison class with itself. -/
theorem complexDeRhamCohomology_mk_wedgeWith_self_comparison_eq_cup {q : ℕ}
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    (αc : TauCeti.complexClosedForms I M q) :
    HodgeAtoms.complexDeRhamComparison I M (q + q)
        (TauCeti.complexDeRhamCohomology.mk I (q + q)
          ⟨TauCeti.SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) αc.1 αc.1,
            smoothForm_wedgeWith_mul_mem_complexClosedForms αc.2 αc.2⟩) =
      (TopCat.of M).singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
        (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
        (P := ModuleCat.of ℂ ℂ) (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
        (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom q q (q + q) rfl
        (HodgeAtoms.complexDeRhamComparison I M q (TauCeti.complexDeRhamCohomology.mk I q αc))
        (HodgeAtoms.complexDeRhamComparison I M q
          (TauCeti.complexDeRhamCohomology.mk I q αc)) :=
  HodgeAtoms.complexDeRhamComparison_wedgeWith_cup I M q q αc αc _ rfl

end WedgeCup

end HodgeAtoms
