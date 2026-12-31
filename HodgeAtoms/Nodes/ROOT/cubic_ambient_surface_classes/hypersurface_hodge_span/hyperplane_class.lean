module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.api.hyperplaneClass_eq_rationalAlgebraicLineBundleFirstChernClass
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.constant_dimension_rational_chern
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.exceptional_hyperplane_hodge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Complexification in terms of the coefficient map between the lifted cochain models. -/
private theorem rationalToComplex_eq_betti (T : TopCat.{0}) (n : ℕ)
    (x : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n) :
    (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).mapIso
        (singularCochainULiftIso ℂ T).1).hom
      (((rationalToComplexBettiCoefficients T).1.2.1 n)
        (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℚ T).1).inv x))) =
      rationalToComplexCohomology T n x := by
  rw [rationalToComplexCohomology_apply, (rationalToComplexBettiCoefficients T).2.2.1 n]
  simp [Functor.mapIso_inv, Functor.mapIso_hom, HomologicalComplex.homologyFunctor_map]
  rfl

/-- The complexification of the hyperplane class of a smooth projective complex variety embedded
in projective space has type `(1,1)`. -/
theorem rationalToComplex_hyperplaneClass_mem
    (Y : Over (Spec (CommRingCat.of ℂ))) (d : ℕ)
    [IsProjective Y.hom] [Smooth Y.hom] [SmoothOfRelativeDimension d Y.hom]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (ComplexPoint Y)]
    {N : ℕ} (i : Y ⟶ (standardProjectiveO1 N).1) [IsClosedImmersion i.left] :
    rationalToComplexCohomology (TopCat.of (ComplexPoint Y)) 2 (hyperplaneClass Y i) ∈
      (deRhamClass (E := Fin d → ℂ) (ComplexPoint Y)).2 1 1 := by
  have : SecondCountableTopology (ComplexPoint Y) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin d → ℂ) (ComplexPoint Y)
  have hInt : ∀ (T : TopCat.{0}) (a : AlgebraicTopology.Singular.Cohomology ℤ T 2),
      complexIntegralClass T 2 a = rationalToComplexCohomology T 2
        ((integralCoefficientMap T 2).hom ((cochainModelComparison ℤ T 2).hom a)) :=
    fun T a => (complexIntegralClass_eq T 2 a).trans (rationalToComplex_eq_betti T 2 _)
  rw [hyperplaneClass_eq_rationalAlgebraicLineBundleFirstChernClass]
  have hc := rationalFirstChern_eq_of_constantDimension Y d (by
      rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from Y.hom]
      infer_instance)
    ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2)
  have h := exceptional_hyperplane_hodge Y d
    ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2)
  rw [hInt] at h
  exact (congrArg (fun t => rationalToComplexCohomology (TopCat.of (ComplexPoint Y)) 2 t ∈
    (deRhamClass (E := Fin d → ℂ) (ComplexPoint Y)).2 1 1) hc).mpr h

end HodgeAtoms
