module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_classChild1
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.exterior_derivative.closed_forms
public import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import SymplecticGeometry.Geometry.Manifold.DeRham.Kahler.Decomposition

public section

open CategoryTheory
open scoped Manifold ContDiff

/-- The de Rham class map and singular Hodge pieces of a complex manifold.
The class map sends a closed form to its native de Rham class and then applies the
complexification of TauCeti's real comparison. The Hodge pieces are the images under
the same comparison of the corresponding native de Rham Hodge pieces.
Specialized to ℂ because the forms are complex-valued and the pieces are of type
`(p,q)`; `TauCeti.deRhamHom` is only the real-coefficient homomorphism, tested not
to provide this complex map (see the node file). -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class"]
noncomputable def HodgeAtoms.deRhamClass
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E]
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [SigmaCompactSpace Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y] [IsManifold 𝓘(ℝ, E) ∞ Y] :
    Σ' (_cl : ∀ k : ℕ, (HodgeAtoms.closedForms E Y).1 k →ₗ[ℂ]
        (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k).obj
          (Opposite.op (TopCat.of Y))),
      (∀ p q : ℕ, Submodule ℂ
        ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (p + q)).obj
          (Opposite.op (TopCat.of Y)) : Type)) :=
  ⟨HodgeAtoms.deRhamClassMap (E := E) Y, fun p q =>
    (TauCeti.complexDeRhamCohomology.hodgePiece
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y) (p + q) p q).map
        (HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E) Y (p + q))⟩
