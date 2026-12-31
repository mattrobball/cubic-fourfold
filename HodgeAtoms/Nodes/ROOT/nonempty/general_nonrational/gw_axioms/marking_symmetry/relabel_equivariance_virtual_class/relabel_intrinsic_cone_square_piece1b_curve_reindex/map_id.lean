module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family

public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open MarkedCurveSections

/-- The value of the identity coherence of `curvePseudofunctor` on an object. -/
lemma curvePseudofunctor_mapId_hom_app (n : ℕ) (a : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (X : (MarkedCurveSections.curvePseudofunctor.{u} n).obj a) :
    ((MarkedCurveSections.curvePseudofunctor.{u} n).mapId a).hom.toNatTrans.app X =
      (MarkedCurveSections.curveId n a.as).hom.app X := by
  unfold MarkedCurveSections.curvePseudofunctor
  rfl

end HodgeAtoms.Stack
