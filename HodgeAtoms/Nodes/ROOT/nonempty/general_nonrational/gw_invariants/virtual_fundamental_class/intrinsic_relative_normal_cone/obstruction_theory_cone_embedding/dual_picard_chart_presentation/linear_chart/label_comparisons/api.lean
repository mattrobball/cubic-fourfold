module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.section_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.reindex_data.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.reindex_vertical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.lift_scalar
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_picard_restricted
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_vertical_maps

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open Pseudofunctor.CoGrothendieck (ι)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open HodgeAtoms.Cones
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
variable {D : Type 1} [Category.{1} D] {K : GrothendieckTopology D}
    {O : Sheaf K CommRingCat.{1}} {Y : D}
    [(K.over Y).HasSheafCompose (forget₂ CommRingCat.{1} RingCat.{1})]
    {P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{1,2}}
    (L : StructureSheafLinearPicardStack K O P)
    {N : SheafOfModules.{1} (ringCatSheaf (O.over Y))}
    {x : ∀ U : Over Y, N.val.obj (op U) → (P.over Y).obj ⟨op U⟩}
    {res : ∀ {U V : Over Y} (f : V ⟶ U) (b : N.val.obj (op U)) (b' : N.val.obj (op V)),
      b' = N.val.map f.op b → (x V b' ⟶ ((P.over Y).map f.op.toLoc).toFunctor.obj (x U b))}
    (A : ChartScalarFamily (chartPicardRestrictedLinear Y P L) N x @res)
    (U : Over Y) (b : N.val.obj (op U))

/-- A change of test with equal slice object and transported label preserves the total object. -/
theorem chartLabelMovedObject (x : ∀ U : Over Y, N.val.obj (op U) → (P.over Y).obj ⟨op U⟩)
    {U' U : Over Y} (h : U' = U) {b' : N.val.obj (op U')} {b : N.val.obj (op U)}
    (hb : HEq b' b) :
    (coGrothendieckPrecomp (Over.forget Y) P).obj (⟨U', x U' b'⟩ : (P.over Y).CoGrothendieck) =
    (coGrothendieckPrecomp (Over.forget Y) P).obj (⟨U, x U b⟩ : (P.over Y).CoGrothendieck) := by
  subst U'
  obtain rfl := eq_of_heq hb
  rfl

/-- The inverse scale and the origin in the slice provide comparisons after forgetting the slice. -/
theorem chartLabelFibreComparisons
    (s : (O.over Y).obj.obj (op U)) (y z w : P.CoGrothendieck)
    (hy : y = (coGrothendieckPrecomp (Over.forget Y) P).obj (⟨U, x U b⟩ : (P.over Y).CoGrothendieck))
    (hz : z = (coGrothendieckPrecomp (Over.forget Y) P).obj
      (⟨U, x U ((show (ringCatSheaf (O.over Y)).obj.obj (op U) from s) • b)⟩ : (P.over Y).CoGrothendieck))
    (hw : w = (coGrothendieckPrecomp (Over.forget Y) P).obj (⟨U, x U 0⟩ : (P.over Y).CoGrothendieck))
    (r : O.obj.obj (op y.base)) (hr : HEq r s) :
    (∃ i : z ≅ (⟨y.base, (L.scalar y.base r).obj y.fiber⟩ : P.CoGrothendieck),
      HEq i.hom ((coGrothendieckPrecomp (Over.forget Y) P).map
        ((ι (P.over Y) U).map (A.scale U s b _ rfl).inv))) ∧
    (∃ i : w ≅ (⟨y.base, (L.monoidal y.base).tensorUnit⟩ : P.CoGrothendieck),
      HEq i.hom ((coGrothendieckPrecomp (Over.forget Y) P).map
        ((ι (P.over Y) U).map (A.origin U).hom))) := by
  subst y z w
  have h : r = (show O.obj.obj (op U.left) from s) := eq_of_heq hr
  subst r
  let F := coGrothendieckPrecomp (Over.forget Y) P
  exact ⟨⟨F.mapIso ((ι (P.over Y) U).mapIso (A.scale U s b _ rfl).symm), HEq.rfl⟩,
    ⟨F.mapIso ((ι (P.over Y) U).mapIso (A.origin U)), HEq.rfl⟩⟩

end HodgeAtoms.Stack
