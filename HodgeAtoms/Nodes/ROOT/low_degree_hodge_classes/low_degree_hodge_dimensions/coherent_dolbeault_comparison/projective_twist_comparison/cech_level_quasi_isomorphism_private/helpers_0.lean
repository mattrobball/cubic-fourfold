module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Homology.QuasiIso
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.AffineRelativeDimension
public import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import Mathlib.Topology.Sheaves.Functors
public import Hironaka.Algebra.Proj.BaseChange
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Ordered.HomotopyEquiv
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.GroupTheory.Complement
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.Topology.AlexandrovDiscrete
public import TauCeti.RingTheory.Ideal.AssociatedGraded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison

/-!
# The canonical ordered Čech analytification comparison

The source and target are the existing ordered Čech complexes of the algebraic
local-fraction twisting sheaf and its native analytic pullback. Homology is the native
homology of those same complexes. The geometric and comparison facts are proved separately.
-/

public section

open TauCeti.CategoryTheory (strictMonoCechComplexFunctor)
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial RingHom
open TopologicalSpace Opposite
attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace HodgeAtoms

/-- The canonical map from `Proj ℂ[x₀,…,x₅]` to the base change of the universal
projective space: the forward map of `standardProjectiveComparison 5`, the general
canonical isomorphism for every `n`. The `Fin 6` over `ℂ` specialization is that
general isomorphism at `n = 5`, which is the `ℙ⁵` case the consumers of this node use;
the coefficient extension `ULift ℤ → ℂ`, the `Proj.map` component, and the structure
component are those of the general construction. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_twist_comparison.cech_level_quasi_isomorphism.projective_space_base_change_map"]
def projectiveSpaceBaseChangeMap :
    Proj (fun n => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ n) ⟶
    ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ)) :=
  (standardProjectiveComparison 5).hom

/-- The fixed base-change map lies over the actual degree-zero structure map of direct Proj. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_twist_comparison.cech_level_quasi_isomorphism.projective_space_base_change_map_over_base"]
theorem projectiveSpaceBaseChangeMap_over_base :
    projectiveSpaceBaseChangeMap ≫ ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)) =
      Proj.toSpecZero (fun n => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ n) ≫
        Scheme.Spec.map (ProjectiveSpace.degreeZeroEquiv (Fin 6) ℂ).symm.toCommRingCatIso.hom.op := by
  have hfst : (standardProjectiveComparison 5).hom ≫
        ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)) =
      Proj.projToSpec (Fin 6) ℂ :=
    IsPullback.isoPullback_hom_fst _
  have hproj : Proj.projToSpec (Fin 6) ℂ =
      Proj.toSpecZero (fun n => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ n) ≫
        Scheme.Spec.map (ProjectiveSpace.degreeZeroEquiv (Fin 6) ℂ).symm.toCommRingCatIso.hom.op := by
    rw [Proj.projToSpec]
    congr 1
  exact hfst.trans hproj

/-- The fixed coefficient-extension pullback map is the canonical base-change isomorphism. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_twist_comparison.cech_level_quasi_isomorphism.projective_space_base_change_map_is_iso"]
theorem projectiveSpaceBaseChangeMap_isIso : IsIso projectiveSpaceBaseChangeMap :=
  (standardProjectiveComparison 5).isIso_hom

end HodgeAtoms
