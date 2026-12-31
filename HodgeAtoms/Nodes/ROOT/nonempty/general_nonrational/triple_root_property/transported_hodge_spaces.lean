module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexPointULiftToBetti
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes
public import Mathlib.RingTheory.Henselian
import TauCeti.Algebra.TensorProduct.BaseChange
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.RingTheory.Coalgebra.TensorProduct
import Mathlib.RingTheory.Bialgebra.TensorProduct
import TauCeti.Algebra.DirectSum.Ring
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

/-- The subspaces `A_Y` and `V_Y` of `hodgeClassSpaces`, carried into the total complex singular
cohomology `⨁ n, H^n(Y(ℂ); ℂ)` on which the restricted quantum Euler operator acts, by
`complexPointULiftToBetti`, the transport used for the bulk insertions of that operator. -/
@[blueprint "ROOT.nonempty.general_nonrational.triple_root_property.transported_hodge_spaces"]
noncomputable def transportedHodgeSpaces (Y : SmoothProjectiveComplexVariety) :
    Submodule ℂ (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) × Submodule ℂ (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) :=
  ((hodgeClassSpaces Y).1.1.map (complexPointULiftToBetti Y.over).toLinearMap,
    (hodgeClassSpaces Y).1.2.map (complexPointULiftToBetti Y.over).toLinearMap)

end HodgeAtoms
