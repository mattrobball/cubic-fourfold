module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.polarized_degree
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class_embedding_degree.embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class_embedding_degree.positive_degree
public import TauCeti.AlgebraicGeometry.Chow.Basic
public import Hironaka.Manifold.DisjointUnion.Defs
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicTopology.MooreComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.Topology.Category.TopCat.Monoidal
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
public import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import TauCeti.Topology.Separation.Sigma
public section
open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry.Chow
open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
namespace HodgeAtoms
/-- A smooth projective surface has a projective embedding into `P^N_C`
with `N ≥ 2` whose pulled-back hyperplane bundle has positive polarized degree. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class.embedding_degree"]
theorem ampleEmbeddingDegree
    (S : SmoothProjectiveComplexVariety)
    (hd : TopologicalSpace.dim S.scheme = 2) :
    letI : SmoothOfRelativeDimension 2 S.over.hom := by
      have h : SmoothOfRelativeDimension (TopologicalSpace.dim S.scheme) S.structureMap := inferInstance
      rwa [hd] at h
    have hN : IsNoetherian S.scheme := inferInstance
    letI : IsLocallyNoetherian S.over.left :=
      AlgebraicGeometry.IsNoetherian.toIsLocallyNoetherian (X := S.scheme) (self := hN)
    have hft : LocallyOfFiniteType S.structureMap := inferInstance
    letI : LocallyOfFiniteType (S.over.left ↘ Spec ↧ℂ) := hft
    letI : DecidableEq S.scheme := Classical.decEq S.scheme
    letI : IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ S.analyticPoint :=
      IsManifold.restrictScalars ℝ
        (inferInstance : IsManifold 𝓘(ℂ, Fin 2 → ℂ) ∞ S.analyticPoint)
    letI : S.scheme.Over (Spec (.of ℂ)) := CategoryTheory.OverClass.ofHom S.structureMap
    letI : IsGrothendieckProjective (S.scheme ↘ Spec ↧ℂ) :=
      Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective S
    ∃ (N : ℕ), 2 ≤ N ∧
      ∃ (i : S.over ⟶ (standardProjectiveO1 N).1) (hI : IsClosedImmersion i.left),
      ∃ (deg : ℤ), 0 < deg ∧
        IsPolarizedDegree ℂ S.scheme
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i.left).obj
            (standardProjectiveO1 N).2) 2 deg := by
  letI : S.scheme.Over (Spec (.of ℂ)) := CategoryTheory.OverClass.ofHom S.structureMap
  letI : IsGrothendieckProjective (S.scheme ↘ Spec ↧ℂ) :=
    Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective S
  obtain ⟨N, hN, i, hI, _⟩ := ampleEmbeddingDegree_embedding S hd
  have hDegree := ampleEmbeddingDegree_positive S hd N i hI
  exact ⟨N, hN, i, hI, hDegree⟩
end HodgeAtoms
