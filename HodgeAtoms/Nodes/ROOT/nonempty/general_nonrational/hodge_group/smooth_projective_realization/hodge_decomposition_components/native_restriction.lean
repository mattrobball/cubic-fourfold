module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.api
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.separated_analytic_points_t2

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization

/-- In each cohomological degree, integration and coefficient lift identify the native piece
with the old closed-form class piece on the same component. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.hodge_decomposition_components.native_restriction"]
theorem hodge_decomposition_component_native_restriction
    (Y : Over (Spec (CommRingCat.of ℂ))) [IsIntegral Y.left] [Smooth Y.hom]
    [IsSeparated Y.hom] [QuasiCompact Y.hom]
    (n p q : ℕ) (hpq : p + q = n) :
    let E := Fin (TopologicalSpace.dim Y.left) → ℂ
    letI : T2Space (ComplexPoint Y) := HodgeAtoms.separated_analytic_points_t2 Y
    letI : SecondCountableTopology (ComplexPoint Y) :=
      HodgeAtoms.generalAnalyticLineBundle_finite_type_second_countable Y
    letI : LocallyCompactSpace (ComplexPoint Y) :=
      ChartedSpace.locallyCompactSpace (E) (ComplexPoint Y)
    letI : IsManifold 𝓘(ℝ, E) ∞ (ComplexPoint Y) :=
      IsManifold.restrictScalars ℝ
        (inferInstance : IsManifold 𝓘(ℂ, E) ∞ (ComplexPoint Y))
    let T := complexAnalytification.obj Y
    let e := (HodgeAtoms.singularCohomologyULiftEquiv ℂ T n).symm
    let V (d : ℕ) := (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) d).obj (Opposite.op (TopCat.of (ComplexPoint Y)))
    let P : Submodule ℂ (V n : Type) := Eq.ndrec (motive := fun d => Submodule ℂ (V d : Type))
      ((HodgeAtoms.deRhamClass (E := E) (ComplexPoint Y)).2 p q) hpq
    let J := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E (ComplexPoint Y)
    let integration := HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E) (ComplexPoint Y) n
    let Q := (TauCeti.complexDeRhamCohomology.hodgePiece J n p q).map integration
    P.map e.toLinearMap = Q.map e.toLinearMap := by
  subst n
  dsimp only
  rw [HodgeAtoms.deRhamClass_snd_eq_map_hodgePiece]

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization
