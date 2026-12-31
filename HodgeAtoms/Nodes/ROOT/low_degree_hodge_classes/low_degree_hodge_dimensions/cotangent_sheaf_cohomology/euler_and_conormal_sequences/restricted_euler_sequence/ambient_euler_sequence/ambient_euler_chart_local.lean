module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.evaluation_chart_arrow
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrowChild1
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrowChild4
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.simultaneous_coordinates
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.ambient_euler_chart_split_api
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "A" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ

/-- On one standard open of Proj, given the one-chart comparisons for the ambient
Euler maps (exactly as produced by `euler_maps_glue`), the restricted pair splits
and the three restricted sheaves are free of ranks 5, 6 and 1. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.ambient_euler_chart_local"]
theorem ambientEulerChartLocal :
    let T : (Proj A : Scheme).Modules := Proj.twistingSheaf A (-1 : ℤ)
    let S : (Proj A : Scheme).Modules := (∐ fun (_ : Fin 6) => T)
    let O : (Proj A : Scheme).Modules := SheafOfModules.unit (Proj A : Scheme).ringCatSheaf
    let Ω : (Proj A : Scheme).Modules := (letI : ((Proj A : Scheme)).Over (Spec (CommRingCat.of ℂ))
          := ⟨(Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom
          (ProjectiveSpace.degreeZeroEquiv (Fin 6) ℂ).symm.toRingHom))⟩; ((Proj A : Scheme)).relativeDifferentials ℂ)
    ∀ (ε : S ⟶ O) (ρ : Ω ⟶ S) (j : Fin 6),
      (∃ iOver : (SheafOfModules.overFunctor (Proj A : Scheme).ringCatSheaf (Proj.basicOpen A (MvPolynomial.X j))).obj S ≅
                (∐ fun (_ : Fin 6) => T.over (Proj.basicOpen A (MvPolynomial.X j))),
          (∀ k : Fin 6,
            (SheafOfModules.overFunctor (Proj A : Scheme).ringCatSheaf (Proj.basicOpen A (MvPolynomial.X j))).map
              (Sigma.ι (fun (_ : Fin 6) => T) k)
              ≫ iOver.hom =
              Sigma.ι (fun (_ : Fin 6) => T.over (Proj.basicOpen A (MvPolynomial.X j))) k) ∧
          ∃ iCot :
              (∐ fun (_ : Fin 6) =>
                  (Scheme.Modules.overEquiv (Proj.basicOpen A (MvPolynomial.X j))).functor.obj (T.over (Proj.basicOpen A (MvPolynomial.X j)))) ≅
                (Scheme.Modules.restrictFunctor (Proj.basicOpen A (MvPolynomial.X j)).ι).obj S,
            (∀ k : Fin 6,
              Sigma.ι (fun (_ : Fin 6) => (Scheme.Modules.overEquiv (Proj.basicOpen A (MvPolynomial.X j))).functor.obj (T.over (Proj.basicOpen A (MvPolynomial.X j)))) k
                ≫ iCot.hom =
                ((Scheme.Modules.overFunctorEquiv (Proj.basicOpen A (MvPolynomial.X j))).app T).hom ≫
                  (Scheme.Modules.restrictFunctor (Proj.basicOpen A (MvPolynomial.X j)).ι).map
                    (Sigma.ι (fun (_ : Fin 6) => T) k)) ∧
            (((Scheme.Modules.overEquiv (Proj.basicOpen A (MvPolynomial.X j))).functor.mapIso iOver.symm
                ≪≫ (Scheme.Modules.overFunctorEquiv (Proj.basicOpen A (MvPolynomial.X j))).app S).hom ≫ (Scheme.Modules.restrictFunctor (Proj.basicOpen A (MvPolynomial.X j)).ι).map ε
                ≫
                ((Scheme.Modules.overFunctorEquiv (Proj.basicOpen A (MvPolynomial.X j))).app O).inv = evaluationChartArrow j) ∧
            ((Scheme.Modules.restrictFunctor (Proj.basicOpen A (MvPolynomial.X j)).ι).map ρ ≫ iCot.inv =
                (cotangentChartFrame j).inv ≫ cotangentChartLocalArrow j)) →
      (∃ hzero :
          (Scheme.Modules.restrictFunctor (Proj.basicOpen A (MvPolynomial.X j)).ι).map ρ ≫
            (Scheme.Modules.restrictFunctor (Proj.basicOpen A (MvPolynomial.X j)).ι).map ε = 0,
        Nonempty
          ((ShortComplex.mk
              ((Scheme.Modules.restrictFunctor (Proj.basicOpen A (MvPolynomial.X j)).ι).map ρ)
              ((Scheme.Modules.restrictFunctor (Proj.basicOpen A (MvPolynomial.X j)).ι).map ε)
              hzero).Splitting)) ∧
      Nonempty
        ((Scheme.Modules.restrictFunctor (Proj.basicOpen A (MvPolynomial.X j)).ι).obj Ω ≅
          SheafOfModules.free {i : Fin 6 // i ≠ j}) ∧
      Nonempty
        ((Scheme.Modules.restrictFunctor (Proj.basicOpen A (MvPolynomial.X j)).ι).obj S ≅
          SheafOfModules.free (Fin 6)) ∧
      Nonempty
        ((Scheme.Modules.restrictFunctor (Proj.basicOpen A (MvPolynomial.X j)).ι).obj O ≅
          SheafOfModules.unit
            ((Proj.basicOpen A (MvPolynomial.X j) : Scheme)).ringCatSheaf) := by
  intro T S O Ω ε ρ j hchart
  exact @HodgeAtoms.ambientEulerChartSplitApi (Proj A)
    (Proj.basicOpen A (MvPolynomial.X j)) T ε j Ω ρ
    (cotangentChartFrame j) (evaluationChartArrow j) (cotangentChartLocalArrow j)
    hchart (HodgeAtoms.evaluationCotangentChartCoordinates j)
