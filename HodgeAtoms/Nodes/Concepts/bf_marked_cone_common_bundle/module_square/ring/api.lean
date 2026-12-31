module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.tests_reindex
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.slice_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.point_j_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalSheafChartTests
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.ring_underlying.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.ring_over_base
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.scalar_pullback
public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {S : Scheme.{0}} {X : StackOver S} (Z W : MarkedConeSlice X)

set_option quotPrecheck false
local notation "O(" Z ")" => (@StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} _ (MarkedConeSlice.F Z) (fun T => MarkedConeSlice.hF Z (op T)) (MarkedConeSlice.site Z))
local notation "C(" Z ")" => AsSmall.{1} (MarkedConeSlice.F Z).CoGrothendieck
local notation "u(" Z ")" => (sliceExtensionTotalComparison (MarkedConeSlice.F Z) ⋙
  (AsSmall.up : _ ⥤ C(Z)))

open Pseudofunctor.CoGrothendieck

local notation "baseOf(" Z ")" => ((AsSmall.down : C(Z) ⥤ _) ⋙
  Pseudofunctor.CoGrothendieck.forget (MarkedConeSlice.F Z) ⋙ Over.forget S)

set_option backward.isDefEq.respectTransparency false in
theorem markedChartTestRing {U : Scheme.{0}} (R : C(W) ⥤ C(Z))
    (a : R.op ⋙ O(Z).obj ≅ O(W).obj)
    (c : R ⋙ baseOf(Z) ≅ baseOf(W))
      (hc : ∀ x, a.inv.app (op x) ≫ eqToHom (CategoryTheory.Functor.congr_obj
        (markedRingUnderlying Z.F Z.hF Z.site) (op (R.obj x))) =
        eqToHom (CategoryTheory.Functor.congr_obj (markedRingUnderlying W.F W.hF W.site) (op x)) ≫
          (Scheme.Γ ⋙ CommRingCat.uliftFunctor.{1}).map (c.hom.app x).op)
    (x : C(W)) (q : C(Z)) (hx : (AsSmall.down.obj x).base.left = U)
    (hq : (AsSmall.down.obj q).base.left = U) (j : R.obj x ≅ q) :
    let D := Over.post (X := x) R ⋙ Over.map j.hom
    ∀ i : normalSheafChartTests W.F x hx ≅ D ⋙ normalSheafChartTests Z.F q hq,
    (∀ V : Over x, (i.inv.app V).left = c.hom.app V.left) →
    let A := @flatSlice_vectorModuleRealization _ Z.F (fun T => Z.hF (op T)) Z.site q
    let B := @flatSlice_vectorModuleRealization _ W.F (fun T => W.hF (op T)) W.site x
    ∀ V : Over x, ∀ s : O(W).obj.obj (op V.left), (i.hom.app V).left.appTop.hom
      (A.choose.hom.app (op (D.obj V)) ((a.inv.app (op V.left)).hom s)).down =
      (B.choose.hom.app (op V) s).down := by
  intro D i hi A B V s
  have hg : (i.hom.app V).left ≫ c.hom.app V.left = 𝟙 _ := by
    rw [← hi V]
    exact congrArg Over.Hom.left (i.hom_inv_id_app V)
  exact markedScalarPullback Z W V (D.obj V) (c.hom.app V.left) (i.hom.app V).left hg
    (a.inv.app (op V.left)) (hc V.left) s

end HodgeAtoms.Stack
