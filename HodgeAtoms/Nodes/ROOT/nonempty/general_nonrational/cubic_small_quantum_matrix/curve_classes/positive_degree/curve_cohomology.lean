module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.finite_projective_twist_resolution.graded_module_lift.chart_fin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.ample_energy_positive.invertible_curve_degree.coherent_cohomology_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.arithmetic_genus_zero
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Finrank
import Hironaka.AnalyticSpace.KSpace

@[expose] public section

attribute [local instance] MvPolynomial.gradedAlgebra

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.positive_degree.curve_cohomology"]
theorem positiveDegreeCurveCohomology :
    (∀ (C : Scheme.{0}) (L : C.Modules)
        (hC : AlgebraicGeometry.IsIntegral C)
        (hcurve : Order.krullDim (C : Type) = (1 : WithBot ℕ∞))
        (n : ℕ)
        (j : C ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ))
        (f : C ⟶ Spec (.of ℂ)),
      letI : C.Over (Spec (.of ℂ)) := ⟨f⟩
      IsClosedImmersion j →
      f = j ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 0))) →
      Nonempty (L ≅ (Scheme.Modules.pullback j).obj
        (Proj.twistingSheaf
          (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) 1)) →
      TauCeti.SheafOfModules.IsInvertible (R := C.ringCatSheaf) L →
      (∀ k, FiniteDimensional ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology L k)) ∧
      (∀ k, 2 ≤ k → Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology L k)) ∧
      (∀ k, letI := Scheme.Modules.cohomologyBaseModule ℂ C (SheafOfModules.unit C.ringCatSheaf) k
        FiniteDimensional ℂ
          (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (SheafOfModules.unit C.ringCatSheaf) k)) ∧
      (∀ k, 2 ≤ k →
        letI := Scheme.Modules.cohomologyBaseModule ℂ C (SheafOfModules.unit C.ringCatSheaf) k
        Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (SheafOfModules.unit C.ringCatSheaf) k))) := by
  intro C L hC hcurve n j f
  letI : C.Over (Spec (.of ℂ)) := ⟨f⟩
  intro hj hf hLine hInvertible
  let A := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ
  let p : Proj A ⟶ Spec (.of ℂ) :=
    Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (A 0)))
  letI : IsClosedImmersion j := hj
  letI : IsProper p := by
    change IsProper (Proj.toSpecZero A ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (A 0))))
    rw [← Proj.toSpecCoeff_def]
    infer_instance
  letI : IsProper j := (IsClosedImmersion.iff_isProper_and_mono j).mp hj |>.1
  have hProper : IsProper (j ≫ p) := by infer_instance
  have hProperC : IsProper (C ↘ Spec (.of ℂ)) := by
    change IsProper f
    rw [hf]
    exact hProper
  letI : C.IsCurveOver ℂ := {
    toIsIntegral := hC
    toIsProper := hProperC
    topologicalKrullDim_eq_one := by
      rw [Scheme.topologicalKrullDim_eq_orderKrullDim C]
      exact hcurve
  }
  letI : TauCeti.SheafOfModules.IsInvertible L := hInvertible
  have hLineCoherent : SheafOfModules.IsCoherent L := chart_fin_invertible_input_coherent n C j L
  have hLineResult := integral_projective_curve_coherent_cohomology_finite C L hLineCoherent
  have hUnitResult := native_structure_cohomology ℂ C (by
    rw [Scheme.IsCurveOver.topologicalKrullDim_eq_one (k := ℂ) (X := C)]
  )
  have hLineFinite : ∀ k, FiniteDimensional ℂ
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology L k) := hLineResult.1
  have hLineVanishing : ∀ k, 2 ≤ k → Subsingleton
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology L k) := by
    intro k hk
    simpa [TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology] using
      hLineResult.2 k (by omega)
  refine ⟨hLineFinite, hLineVanishing, hUnitResult.1, ?_⟩
  intro k hk
  letI := Scheme.Modules.cohomologyBaseModule ℂ C (SheafOfModules.unit C.ringCatSheaf) k
  exact hUnitResult.2 k (by omega)

end HodgeAtoms
