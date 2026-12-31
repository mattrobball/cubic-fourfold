module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.Group
public import TauCeti.AlgebraicGeometry.RelativeSpec.Graded
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.cone_stack_presentation_public.gradedConeProj
public import TauCeti.CategoryTheory.EquivalenceRelation

/-! # Cone-stack presentations over a scheme chart

A presentation over a scheme chart by the action of a vector group on a relative cone,
with the action groupoid identified with the Čech groupoid of a smooth surjective atlas.
-/

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry Bicategory DirectSum TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u



/-- Over an affine open `W` of `U`, the canonical chart of the graded relative spectrum:
`C₁ ×_U W` is `Spec` of the graded sections on `W`. Built from
`CommMon.isPullback_relativeSpecCover` and `GradedQuasicoherentAlgebra.gradedSectionsEquiv`. -/
def gradedConeChartIso {U : Scheme.{u}} (B : HodgeAtoms.Cones.GradedConeAlgebra U)
    (W : U.affineOpens) :
    pullback (gradedConeProj B) W.1.ι ≅
      Spec (CommRingCat.of (⨁ n, Γ(B.B.obj.X n, W.1))) :=
  let A := (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B.B).obj
  (pullbackSymmetry W.1.ι (gradedConeProj B)).symm ≪≫
    (CategoryTheory.CommMon.isPullback_relativeSpecCover A W).isoPullback.symm ≪≫
    Scheme.Spec.mapIso
      ((GradedQuasicoherentAlgebra.gradedSectionsEquiv B.B W.1 W.2).toRingEquiv.toCommRingCatIso.op)





-- `toQuasicoherentAlgebra` is not exposed, so the chart comparison is type-correct only
-- once semireducible projections of that direct-sum algebra are unfolded.

-- The affine gluing diagram has morphisms only for principal open inclusions.
-- Such inclusions inside both charts cover the smaller chart.


end HodgeAtoms.Stack
