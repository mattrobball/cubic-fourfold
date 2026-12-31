module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.stable_map_lines_action.api

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
abbrev stableMapExplicitAbsoluteForgetful
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    (stableMapDMRealization Y n β).X.toSchPseudofunctor ⟶
      sliceExtension (prestableCurveStack n (Spec (.of ℂ))) :=
  sliceExtensionMap (stableMapExplicitForgetfulSlice Y n β)

end HodgeAtoms.Stack
