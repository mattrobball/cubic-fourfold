module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_classChild1
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.exterior_derivative.closed_forms
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_wedge_vanishes.wedge_zero.wedge_cup_data
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_wedge_vanishes.wedge_zero.wedge_form_eq
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_wedge_vanishes.wedge_zero.harmonic_wedge_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.harmonic_forms_public.smoothHermitianHodgeData

public section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace HodgeAtoms

/-- On a compact Kähler manifold `X`, if a closed two-form `η` equals the Kähler fundamental
two-form `ω_σ`, `α` is a harmonic closed `k`-form, and the cup product of their de Rham classes
vanishes, then `ω_σ ∧ α = 0`. -/
theorem kahlerWedge_eq_zero_of_cup_eq_zero
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    [T2Space X] [SecondCountableTopology X] [CompactSpace X]
    (σ : TauCeti.SmoothTwoForm 𝓘(ℝ, E) X)
    (hσ : σ.IsKahler (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E X))
    (k : ℕ) :
    letI : IsManifold 𝓘(ℝ, E) ∞ X :=
      (underlyingRealTangent (Module.finrank ℂ E) rfl X).2.1
    ∀ (η : (closedForms E X).1 2)
      (_hη : η.1 = ((smoothKFormsToSmoothFormEquiv (E := E) X 2).symm
          (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM σ)))
      (α : (closedForms E X).1 k)
      (_hHarm : α.1 ∈ (smoothHermitianHodgeData hσ.compatible.metric
        (fun x v w => by
          convert hσ.compatible.metric_inner_apply_apply x v w using 3 <;>
            exact (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x _).symm)).2.2.1 k)
      (_hcup0 :
        (TopCat.of X).singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
          (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
          (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom 2 k (2 + k) rfl
          (deRhamClassMap (E := E) X 2 η)
          (deRhamClassMap (E := E) X k α) = 0),
      (wedgeAlgebra (𝓘(ℝ, E)) X).1 2 k
        ((smoothKFormsToSmoothFormEquiv (E := E) X 2).symm
          (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM σ)) α.1 = 0 := by
  let : IsManifold 𝓘(ℝ, E) ∞ X :=
    (underlyingRealTangent (Module.finrank ℂ E) rfl X).2.1
  intro η hη α hHarm hcup0
  obtain ⟨hclosed, hcl_ηα⟩ :=
    wedge_deRhamClassMap_eq_zero_of_cup_eq_zero (E := E) (X := X) 2 k η α hcup0
  obtain ⟨hclosed', hcl'⟩ :=
    wedge_deRhamClassMap_eq_zero_of_form_eq (E := E) (X := X) 2 k η.1 _ hη α hclosed hcl_ηα
  exact kahlerWedge_eq_zero_of_deRhamClassMap_eq_zero
    (E := E) (X := X) σ hσ k α hHarm hclosed' hcl'

end HodgeAtoms
