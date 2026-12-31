module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_aux.api

public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open MarkedCurveSections

/-- The underlying total-space map of the composition coherence of `curvePseudofunctor` on an
object is the total-space map of the canonical pullback-composition isomorphism. -/
lemma curveComp_hom_app_familyHom_left_hom (n : ℕ)
    {a b c : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b) (g : b ⟶ c)
    (X : MarkedCurveSections.Curve n a.as.unop) :
    (MarkedCurveSections.familyHom
      (((MarkedCurveSections.curveComp n f.as g.as).hom.app X).hom)).left.hom =
      ((MarkedCurveFamily.pullbackCompIso f.as.unop g.as.unop n).app
        (MarkedCurveSections.familyOf X.obj)).hom.1.left.hom := by
  unfold MarkedCurveSections.curveComp
  simp only [NatIso.ofComponents_hom_app, Functor.Elements.isoMk_hom,
    Functor.Elements.homMk]
  have hto : ((Cat.Hom.toNatIso ((markedCurveStack n).mapComp f.as.toLoc g.as.toLoc)).app X.obj).hom =
      ((markedCurveStack n).mapComp f.as.toLoc g.as.toLoc).hom.toNatTrans.app X.obj := by
    change (Cat.Hom.toNatIso ((markedCurveStack n).mapComp f.as.toLoc g.as.toLoc)).hom.app X.obj =
      ((markedCurveStack n).mapComp f.as.toLoc g.as.toLoc).hom.toNatTrans.app X.obj
    rw [Cat.Hom.toNatIso_hom]
  rw [hto, familyHom_left_hom_aux]
  let Xinv := (ShrinkHoms.inverse ((markedCurveFamilies n).obj { as := a.as })).obj X.obj
  change (((ShrinkHoms.inverse ((markedCurveFamilies n).obj c)).map
      ((ShrinkHoms.functor ((markedCurveFamilies n).obj c)).map
        (((markedCurveFamilies n).mapComp f.as.toLoc g.as.toLoc).hom.toNatTrans.app Xinv))).hom.iso.hom.1.left.hom) = _
  rw [shrinkHoms_inverse_map_functor_map]
  exact markedCurveFamilies_mapComp_hom_app_left_hom n f.as.toLoc g.as.toLoc Xinv

end HodgeAtoms.Stack
