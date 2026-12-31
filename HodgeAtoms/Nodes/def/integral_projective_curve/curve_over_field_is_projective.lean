module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import TauCeti.AlgebraicGeometry.Curves.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.native_proj_geometry_facts
import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite

public section

open AlgebraicGeometry CategoryTheory

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- A curve over a field `k` (integral, proper, of dimension one) has projective structure
morphism: it is a closed subscheme of some `ℙ^d` over `Spec k`. -/
@[blueprint "curve_over_field_is_projective"]
theorem curveOver_isProjective {k : Type u} [Field k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] [X.IsCurveOver k] :
    IsProjective (X ↘ Spec (.of k)) := by
  have hdim : topologicalKrullDim X ≤ 1 :=
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one (k := k) (X := X)).le
  obtain ⟨n, i, hi, hcomp⟩ :=
    HodgeAtoms.proper_curve_h_projective k X (X ↘ Spec (.of k)) hdim
  have hP := Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.native_proj_projective k n
  obtain ⟨P⟩ := hP.nonempty_presentation
  have hmap : Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) ≫
        (Scheme.Spec.mapIso
          (ProjectiveSpace.degreeZeroEquiv (Fin (n + 1)) k).toCommRingCatIso.op).symm.hom =
      Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap k (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k 0))) := by
    congr 1
  have := P.isClosedImmersion
  refine ⟨⟨@ProjectiveSpace.Presentation.mk _ _ _ P.ambientDimension (i ≫ P.immersion)
    inferInstance ?_⟩⟩
  have h2 := P.immersion_toBase.trans hmap
  rw [Category.assoc]
  erw [h2]
  exact hcomp

end HodgeAtoms
