module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.Hodge.Filtration
public import HodgeConjecture.Definitions.AlgebraicGeometry.Cohomology.GlobalSections
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cohomology.SingularSheafComparison
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.SubdivisionCochain
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import Other.AlgebraicGeometry.Cohomology.GlobalSections
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveParacompact
import Other.AlgebraicGeometry.Cohomology.SupportHypercohomology

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace

namespace HodgeAtoms.TwistInvariance

local instance sheafForgetAdditive {T : Type} [TopologicalSpace T] :
    (TopCat.Sheaf.forget AddCommGrpCat.{0} (TopCat.of T)).Additive :=
  TopCat.Sheaf.instAdditivePresheafForget

local instance globalSections_globalSections_additive {T : Type} [TopologicalSpace T] :
    (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor
      (TopCat.of T)).Additive :=
  (fun (Y : TopCat.{0}) => (inferInstance :
    (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y).Additive))
    (TopCat.of T)

/- The hypercohomology comparison below is induced by the canonical constant-sheaf augmentation
into the sheafified singular-cochain complex. -/



end HodgeAtoms.TwistInvariance

end
