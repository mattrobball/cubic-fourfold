module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_classChild1
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.exterior_derivative.closed_forms
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_wedge_vanishes.wedge_zero.de_rham_class_fst
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.kahler_lefschetz_harmonic
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_wedge_vanishes.harmonic_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.harmonic_forms_public.smoothHermitianHodgeData

public section

open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace HodgeAtoms

/-- On a compact Kähler manifold `X`, if `α` is a harmonic closed `k`-form and `ω_σ ∧ α` is closed
with zero de Rham class, then `ω_σ ∧ α = 0`. -/
theorem kahlerWedge_eq_zero_of_deRhamClassMap_eq_zero
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    [T2Space X] [SecondCountableTopology X] [CompactSpace X]
    (σ : TauCeti.SmoothTwoForm 𝓘(ℝ, E) X)
    (hσ : σ.IsKahler (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E X))
    (k : ℕ) :
    letI : IsManifold 𝓘(ℝ, E) ∞ X :=
      (underlyingRealTangent (Module.finrank ℂ E) rfl X).2.1
    ∀ (α : (closedForms E X).1 k)
      (_hHarm : α.1 ∈ (smoothHermitianHodgeData hσ.compatible.metric
        (fun x v w => by
          convert hσ.compatible.metric_inner_apply_apply x v w using 3 <;>
            exact (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x _).symm)).2.2.1 k)
      (hclosed : (wedgeAlgebra (𝓘(ℝ, E)) X).1 2 k
        ((smoothKFormsToSmoothFormEquiv (E := E) X 2).symm
          (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM σ)) α.1 ∈
        (closedForms E X).1 (2 + k))
      (_hcl : deRhamClassMap (E := E) X (2 + k)
        ⟨(wedgeAlgebra (𝓘(ℝ, E)) X).1 2 k
          ((smoothKFormsToSmoothFormEquiv (E := E) X 2).symm
          (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM σ)) α.1, hclosed⟩ = 0),
      (wedgeAlgebra (𝓘(ℝ, E)) X).1 2 k
        ((smoothKFormsToSmoothFormEquiv (E := E) X 2).symm
          (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM σ)) α.1 = 0 := by
  let : IsManifold 𝓘(ℝ, E) ∞ X :=
    (underlyingRealTangent (Module.finrank ℂ E) rfl X).2.1
  intro α hHarm hclosed hcl
  have hcl' : (deRhamClass (E := E) X).1 (2 + k)
      ⟨(wedgeAlgebra (𝓘(ℝ, E)) X).1 2 k
        ((smoothKFormsToSmoothFormEquiv (E := E) X 2).symm
          (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM σ)) α.1, hclosed⟩ = 0 :=
    (deRhamClass_fst_apply (E := E) (X := X) (2 + k) _).trans hcl
  have hHarm' : (wedgeAlgebra (𝓘(ℝ, E)) X).1 2 k
      ((smoothKFormsToSmoothFormEquiv (E := E) X 2).symm
          (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM σ)) α.1 ∈
      (smoothHermitianHodgeData hσ.compatible.metric
        (fun x v w => by
          convert hσ.compatible.metric_inner_apply_apply x v w using 3 <;>
            exact (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x _).symm)).2.2.1 (2 + k) :=
    kahlerLefschetz_preserves_harmonic (E := E) (M := X) σ hσ k α.1 hHarm
  have hzero : (⟨(wedgeAlgebra (𝓘(ℝ, E)) X).1 2 k
      ((smoothKFormsToSmoothFormEquiv (E := E) X 2).symm
          (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM σ)) α.1, hclosed⟩ :
      (closedForms E X).1 (2 + k)) = 0 :=
    primitiveHodgeRiemann_primitive_form_wedge_vanishes_harmonic_zero
      (E := E) (X := X) σ hσ (2 + k) _ hHarm' hcl'
  exact (congrArg Subtype.val hzero).trans Submodule.coe_zero

end HodgeAtoms
