module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import TauCeti.Topology.ComplexProjectiveSpace.Projectivization

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The continuous homogeneous-coordinate map from analytic projective space to the
complex points of the standard algebraic projective space. -/
@[blueprint "standard_projective_complex_point_map"]
noncomputable def standardProjectiveComplexPointMap (n : ℕ) :
    C(TauCeti.ComplexProjectiveSpace n, ComplexPoint (standardProjectiveO1 n).1) :=
  let P := Over.mk (ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of ℂ)))
  let e := standardProjectiveComparison n
  have h1 : e.hom ≫ P.hom = Proj.projToSpec (Fin (n + 1)) ℂ :=
    IsPullback.isoPullback_hom_fst _
  have hProj : (standardProjectiveO1 n).1.hom = Proj.projToSpec (Fin (n + 1)) ℂ := by
    change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) = _
    rw [Proj.toSpecCoeff_def]
    rfl
  have h : e.hom ≫ P.hom = (standardProjectiveO1 n).1.hom :=
    h1.trans hProj.symm
  let fromP : P ⟶ (standardProjectiveO1 n).1 :=
    Over.homMk e.inv (by rw [← h, Iso.inv_hom_id_assoc])
  let lines := TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n
  (Point.continuousMap fromP).comp
    ((⟨AlgebraicGeometry.ComplexProjectiveSpace.projectivizationToComplexPoint,
      AlgebraicGeometry.ComplexProjectiveSpace.continuous_projectivizationToComplexPoint⟩ :
      C(_, ComplexPoint P)).comp
      ⟨lines, lines.continuous⟩)

end HodgeAtoms
