module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4_public.projectiveSpace_fin_isIntegral
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Lie.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
import Mathlib.CategoryTheory.Groupoid.VertexGroup
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.ModelTheory.Basic
import Mathlib.Topology.Category.TopCat.Monoidal
import Mathlib.Topology.GDelta.MetrizableSpace
import TauCeti.RingTheory.Ideal.AssociatedGraded
import TauCeti.Topology.Separation.Sigma

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

set_option linter.style.haveILetI false

/-- Standard projective space is smooth of dimension `n`, and its complex-point space is
Hausdorff and second countable. -/
@[blueprint "standard_projective_o1_hypotheses"]
theorem standardProjectiveO1_hypotheses (n : ℕ) :
    SmoothOfRelativeDimension n (standardProjectiveO1 n).1.hom ∧
      T2Space (ComplexPoint (standardProjectiveO1 n).1) ∧
      SecondCountableTopology (ComplexPoint (standardProjectiveO1 n).1) := by
  let P := Over.mk (ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of ℂ)))
  let e := standardProjectiveComparison n
  have heq : e.hom ≫ P.hom = (standardProjectiveO1 n).1.hom := by
    have h1 : e.hom ≫ P.hom = Proj.projToSpec (Fin (n + 1)) ℂ :=
      IsPullback.isoPullback_hom_fst _
    have hProj : (standardProjectiveO1 n).1.hom = Proj.projToSpec (Fin (n + 1)) ℂ := by
      change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) = _
      rw [Proj.toSpecCoeff_def]
      rfl
    exact h1.trans hProj.symm
  haveI : SmoothOfRelativeDimension n P.hom :=
    projective_space_smooth_relative_dimension n
  haveI : IsIso e.hom := inferInstance
  haveI : SmoothOfRelativeDimension 0 e.hom := inferInstance
  have hSmoothComp : SmoothOfRelativeDimension (0 + n) (e.hom ≫ P.hom) := inferInstance
  have hSmooth : SmoothOfRelativeDimension n (standardProjectiveO1 n).1.hom := by
    rw [zero_add] at hSmoothComp
    exact heq ▸ hSmoothComp
  have hT2P : T2Space (ComplexPoint P) := inferInstance
  let eOver : P ≅ (standardProjectiveO1 n).1 :=
    Over.isoMk e.symm (by
      change e.inv ≫ (standardProjectiveO1 n).1.hom = P.hom
      rw [← heq, Iso.inv_hom_id_assoc])
  let eTop := Point.isoMapHomeomorph eOver
  have hT2 : T2Space (ComplexPoint (standardProjectiveO1 n).1) := by
    letI : T2Space (ComplexPoint P) := hT2P
    exact eTop.t2Space
  have hProj : IsProjective P.hom := by
    change IsProjective
      (ProjectiveSpace.toBase (Fin (n + 1)) (Spec ↧ℂ))
    refine ⟨⟨{
      ambientDimension := n
      immersion := 𝟙 (_root_.ProjectiveSpace (Fin (n + 1)) (Spec ↧ℂ))
      immersion_toBase := by simp
    }⟩⟩
  have hSC_P : SecondCountableTopology (ComplexPoint P) := by
    letI : IsProjective P.hom := hProj
    letI : AlgebraicGeometry.IsIntegral P.left := by
      change AlgebraicGeometry.IsIntegral
        (_root_.ProjectiveSpace (Fin (n + 1)) (Spec (CommRingCat.of ℂ)))
      exact HodgeAtoms.TwistInvariance.projectiveSpace_fin_isIntegral ℂ n
    letI : SmoothOfRelativeDimension n P.hom := projective_space_smooth_relative_dimension n
    letI : AlgebraicGeometry.Smooth P.hom :=
      AlgebraicGeometry.SmoothOfRelativeDimension.smooth n P.hom
    exact AlgebraicGeometry.ComplexPoint.secondCountableTopology (X := P)
  have hSC : SecondCountableTopology (ComplexPoint (standardProjectiveO1 n).1) := by
    letI : SecondCountableTopology (ComplexPoint P) := hSC_P
    exact eTop.symm.secondCountableTopology
  exact ⟨hSmooth, hT2, hSC⟩

end HodgeAtoms
