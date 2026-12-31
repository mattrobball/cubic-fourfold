module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleChartToRelProj
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.gradedSymmetricAlgebra_isGeneratedInDegreeOne
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.DegreeOne

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- The pullback twisting-sheaf comparison along
`symmetricAlgebraSectionsGradedHomInv` is an isomorphism in every degree, because the
graded sections ring is generated in degree one. -/
@[blueprint "tautological_o1_chart_sym_twist_isIso"]
theorem tautologicalO1_chart_sym_twist_isIso {T : Scheme.{u}}
    (D : QuasicoherentSheaf T) (U : T.affineOpens) (n : ℤ) :
    IsIso (Proj.pullbackTwistingSheafMap
      (HodgeAtoms.Stack.symmetricAlgebraSectionsGradedHomInv D U.1 U.2)
      (HodgeAtoms.Stack.symmetricAlgebraSectionsGradedHomInv_irrelevant D U.1 U.2)
      n) :=
  Proj.isIso_pullbackTwistingSheafMap
    (HodgeAtoms.Stack.symmetricAlgebraSectionsGradedHomInv D U.1 U.2)
    (HodgeAtoms.Stack.symmetricAlgebraSectionsGradedHomInv_irrelevant D U.1 U.2)
    (fun x : ((gradedSymmetricAlgebra T).obj D).obj.gradedSectionsGrading U.1 1 => (x : _))
    (fun x => x.property)
    (Proj.iSup_basicOpen_eq_top_of_adjoin_eq_top _
      ((CommMon.isGeneratedInDegreeOne_iff.mp
        (HodgeAtoms.Stack.gradedSymmetricAlgebra_isGeneratedInDegreeOne D)) U.1 U.2))
    n

end HodgeAtoms
