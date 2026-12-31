module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512




set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor








/-- The derived direct-image unit identification and the ordinary projection isomorphism
both satisfy their Laurent monomial compatibility conditions. -/
def SplitTorusProjectionFormulaData.IsMonomialNormalized {S : Scheme.{u}} {r : ℕ}
    {Y : StackOver S} {hY : IsDeligneMumford Y.X}
    (pf : SplitTorusProjectionFormulaData r Y hY) : Prop :=
  SplitTorusProjectionFormulaData.DerivedUnitMatchesMonomials pf ∧
    SplitTorusProjectionFormulaData.ModuleFormulaMatchesMonomials pf




end HodgeAtoms
