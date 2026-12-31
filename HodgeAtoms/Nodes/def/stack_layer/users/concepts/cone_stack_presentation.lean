module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.Group
public import TauCeti.AlgebraicGeometry.RelativeSpec.Graded
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.graded_cone_algebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.sections
public import Mathlib.CategoryTheory.Groupoid.Discrete

/-! # Cone-stack presentations over a scheme chart

A presentation over a scheme chart by the action of a vector group on a relative cone,
with the action groupoid identified with the Čech groupoid of a smooth surjective atlas.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry Bicategory DirectSum TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The cone scheme of a graded cone algebra: the underlying scheme of
`TauCeti.AlgebraicGeometry.gradedRelativeSpec` applied to its coordinate algebra. -/
abbrev gradedConeScheme {U : Scheme.{u}} (B : HodgeAtoms.Cones.GradedConeAlgebra U) :
    Scheme.{u} :=
  ((gradedRelativeSpec U).obj (op B.B)).fst.left







-- `toQuasicoherentAlgebra` is not exposed, so the chart comparison is type-correct only
-- once semireducible projections of that direct-sum algebra are unfolded.

-- The affine gluing diagram has morphisms only for principal open inclusions.
-- Such inclusions inside both charts cover the smaller chart.


end HodgeAtoms.Stack
