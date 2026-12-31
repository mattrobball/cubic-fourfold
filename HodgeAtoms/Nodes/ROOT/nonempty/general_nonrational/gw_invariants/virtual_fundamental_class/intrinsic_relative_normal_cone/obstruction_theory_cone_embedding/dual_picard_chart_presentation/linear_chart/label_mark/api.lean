module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.section_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.reindex_data.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.reindex_vertical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.lift_scalar
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_picard_restricted
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_vertical_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.label_zero_base.api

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

/-- In the labelled diagram both comparisons have canonical equality arrows as bases. -/
theorem chartLabelFibreBase (s : (O.over Y).obj.obj (op U)) (y z w : P.CoGrothendieck)
    (hy : y = (coGrothendieckPrecomp (Over.forget Y) P).obj (⟨U, x U b⟩ : (P.over Y).CoGrothendieck))
    (hz : z = (coGrothendieckPrecomp (Over.forget Y) P).obj
      (⟨U, x U ((show (ringCatSheaf (O.over Y)).obj.obj (op U) from s) • b)⟩ : (P.over Y).CoGrothendieck))
    (hw : w = (coGrothendieckPrecomp (Over.forget Y) P).obj (⟨U, x U 0⟩ : (P.over Y).CoGrothendieck))
    (r : O.obj.obj (op y.base)) (hr : HEq r s)
    (i : z ⟶ (⟨y.base, (L.scalar y.base r).obj y.fiber⟩ : P.CoGrothendieck))
    (j : w ⟶ (⟨y.base, (L.monoidal y.base).tensorUnit⟩ : P.CoGrothendieck))
    (hi : HEq i ((coGrothendieckPrecomp (Over.forget Y) P).map
        ((ι (P.over Y) U).map (A.scale U s b _ rfl).inv)))
    (hj : HEq j ((coGrothendieckPrecomp (Over.forget Y) P).map
        ((ι (P.over Y) U).map (A.origin U).hom))) :
    (∃ h, i.base = eqToHom h) ∧ (∃ h, j.base = eqToHom h) := by
  subst y z w
  have h : r = (show O.obj.obj (op U.left) from s) := eq_of_heq hr
  subst r
  exact ⟨chartLabelOverIdentity rfl rfl i (A.scale U s b _ rfl).inv
    (hi.trans (heq_of_eq (coGrothendieckPrecomp_ι (Over.forget Y) P U (A.scale U s b _ rfl).inv))),
    chartLabelOverIdentity rfl rfl j (A.origin U).hom
    (hj.trans (heq_of_eq (coGrothendieckPrecomp_ι (Over.forget Y) P U (A.origin U).hom)))⟩

/-- Equal slice tests with equal underlying arrows have equal images under reindexing. -/
theorem chartLabelArrowBase {W : Scheme.{0}} (θ : Over W ⥤ Over Y)
    {u v u' v' : Over W} (hu : u' = u) (hv : v' = v)
    (f : v ⟶ u) (f' : v' ⟶ u') (hf : HEq f'.left f.left) :
    HEq (θ.map f').left (θ.map f).left := by
  subst u' v'
  have hff : f' = f := (Over.forget W).map_injective (eq_of_heq hf)
  subst f'
  rfl

/-- At the identity test the restricted label is the original section. -/
theorem chartLabelIdentityObject {W : Scheme.{0}} (θ : Over W ⥤ Over Y)
    (x : ∀ U : Over Y, N.val.obj (op U) → (P.over Y).obj ⟨op U⟩)
    {u v : Over W} (e : u = v) (f : u ⟶ v) (h : HEq f.left (𝟙 v.left))
    (a : N.val.obj (op (θ.obj v))) :
    (⟨(θ.obj v).left, x (θ.obj v) a⟩ : P.CoGrothendieck) =
      (coGrothendieckPrecomp (Over.forget Y) P).obj
        (⟨θ.obj u, x (θ.obj u) (N.val.map (θ.map f).op a)⟩ : (P.over Y).CoGrothendieck) := by
  subst u
  have h1 : f = 𝟙 v := (Over.forget W).map_injective (eq_of_heq h)
  have h2 : N.val.map (θ.map f).op a = a := by
    rw [h1, θ.map_id, op_id, N.val.map_id]
    rfl
  rw [h2]
  rfl

/-- Changing the base by an isomorphism and returning by its inverse leaves only transport. -/
theorem chartLabelOriginCancel (R : D ⥤ P.CoGrothendieck) {d d' e : D} (h : d = d')
    (β : e ≅ d') {z : P.CoGrothendieck} (f : z ⟶ R.obj d') :
    HEq ((f ≫ R.map β.inv) ≫ R.map (eqToIso h ≪≫ β.symm).inv) f := by
  subst d
  simp

end HodgeAtoms.Stack
