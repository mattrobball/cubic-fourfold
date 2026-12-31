module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.unit_spec
public import HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.unit_property
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.basic
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra

universe u

noncomputable def relativeProjTwistingSheafUnit
    {S : Scheme.{u}}
    (A : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.QuasiCoherentGradedAlgebra S) :=
  Classical.choose (relativeProjTwistingSheafUnitSpec A)

/-- The canonical relative twisting-sheaf unit is the morphism chosen by the unit
specification, hence agrees with the affine unit on every chart. -/
theorem relativeProjTwistingSheafUnit_agreesOnCharts
    {S : Scheme.{u}}
    (A : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.QuasiCoherentGradedAlgebra S) :
    relativeProjTwistingSheafUnitAgreesOnCharts A (relativeProjTwistingSheafUnit A) :=
  Classical.choose_spec (relativeProjTwistingSheafUnitSpec A)

end HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra

end
