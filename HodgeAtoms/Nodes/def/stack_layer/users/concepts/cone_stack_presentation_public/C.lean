module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.Group
public import TauCeti.AlgebraicGeometry.RelativeSpec.Graded
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.cone_stack_presentation_public.ConeStackPresentation

/-! # Cone-stack presentations over a scheme chart

A presentation over a scheme chart by the action of a vector group on a relative cone,
with the action groupoid identified with the Čech groupoid of a smooth surjective atlas.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry Bicategory DirectSum TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u





variable {X E : SchPseudofunctor.{u}} {p : E ⟶ X} {U : Scheme.{u}}
  {u : (schemeStack U).toSchPseudofunctor ⟶ X}

/-- The presenting cone: the underlying scheme of `gradedRelativeSpec U` on the coordinate algebra. -/
abbrev ConeStackPresentation.C₁ (pres : ConeStackPresentation p U u) : Scheme.{u} :=
  gradedConeScheme pres.B


-- `toQuasicoherentAlgebra` is not exposed, so the chart comparison is type-correct only
-- once semireducible projections of that direct-sum algebra are unfolded.

-- The affine gluing diagram has morphisms only for principal open inclusions.
-- Such inclusions inside both charts cover the smaller chart.


end HodgeAtoms.Stack
