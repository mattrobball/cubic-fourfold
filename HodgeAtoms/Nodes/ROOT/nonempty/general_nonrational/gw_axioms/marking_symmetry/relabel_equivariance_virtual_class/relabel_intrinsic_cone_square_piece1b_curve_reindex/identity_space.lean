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

/-- The underlying total-space map of the identity coherence of `curvePseudofunctor` on an
object is the first projection of the pulled-back total space. -/
lemma curveId_hom_app_familyHom_left_hom (n : ℕ) (a : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (X : MarkedCurveSections.Curve n a.as.unop) :
    (MarkedCurveSections.familyHom
      (((MarkedCurveSections.curveId n a.as).hom.app X).hom)).left.hom =
      pullback.fst (MarkedCurveSections.familyOf X.obj).space.hom.hom
        (InducedCategory.Hom.hom (AlgSpace.ofScheme.map (𝟙 a.as.unop))) := by
  unfold MarkedCurveSections.curveId
  simp only [NatIso.ofComponents_hom_app, Functor.Elements.isoMk_hom,
    Functor.Elements.homMk]
  have hto : ((Cat.Hom.toNatIso ((markedCurveStack n).mapId { as := a.as })).app X.obj).hom =
      ((markedCurveStack n).mapId { as := a.as }).hom.toNatTrans.app X.obj := by
    change (Cat.Hom.toNatIso ((markedCurveStack n).mapId { as := a.as })).hom.app X.obj =
      ((markedCurveStack n).mapId { as := a.as }).hom.toNatTrans.app X.obj
    rw [Cat.Hom.toNatIso_hom]
  rw [hto, familyHom_left_hom_aux]
  let Xinv := (ShrinkHoms.inverse ((markedCurveFamilies n).obj { as := a.as })).obj X.obj
  change (((ShrinkHoms.inverse ((markedCurveFamilies n).obj a)).map
      ((ShrinkHoms.functor ((markedCurveFamilies n).obj a)).map
        (((markedCurveFamilies n).mapId a).hom.toNatTrans.app Xinv))).hom.iso.hom.1.left.hom) = _
  rw [shrinkHoms_inverse_map_functor_map]
  exact markedCurveFamilies_mapId_hom_app_left_hom n a Xinv

end HodgeAtoms.Stack
