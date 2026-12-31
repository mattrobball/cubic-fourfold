module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.tests_reindex
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.slice_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.point_j_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalSheafChartTests
public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {S : Scheme.{0}} {X : StackOver S} (Z W : MarkedConeSlice X)

set_option quotPrecheck false
local notation "C(" Z ")" => AsSmall.{1} (MarkedConeSlice.F Z).CoGrothendieck
local notation "u(" Z ")" => (sliceExtensionTotalComparison (MarkedConeSlice.F Z) ⋙
  (AsSmall.up : _ ⥤ C(Z)))

open Pseudofunctor.CoGrothendieck

local notation "baseOf(" Z ")" => ((AsSmall.down : C(Z) ⥤ _) ⋙
  Pseudofunctor.CoGrothendieck.forget (MarkedConeSlice.F Z) ⋙ Over.forget S)

set_option backward.isDefEq.respectTransparency false in
/-- Over a corresponding pair of flat points of two marked slices the
reindexing preserves the tests over the common underlying scheme. -/
theorem markedFlatBaseComparison
    (r : (StackOver.ofSlice W.F W.hF W.hStk).X.toSchPseudofunctor ⟶
      (StackOver.ofSlice Z.F Z.hF Z.hStk).X.toSchPseudofunctor)
    (R : C(W) ⥤ C(Z)) (j : u(W) ⋙ R ≅ map r ⋙ u(Z)) :
    ∃ a : R ⋙ baseOf(Z) ≅ baseOf(W), ∀ y,
      let x := (u(W)).obj y
      let z := (u(Z)).obj ((map r).obj y)
      let h : (AsSmall.down.obj x).base.left = y.base := y.fiber.2
      let k : (AsSmall.down.obj z).base.left = y.base := ((map r).obj y).fiber.2
      let L := (Over.post (X := x) R) ⋙ Over.map (j.hom.app y)
      ∃ e : L ⋙ normalSheafChartTests Z.F z k ≅ normalSheafChartTests W.F x h,
        ∀ V : Over x, (e.hom.app V).left = a.hom.app V.left := by
  have : (u(W)).IsEquivalence := sliceExtensionTotalComparison_comp_AsSmall_up_isEquivalence W.F
  let p : (map r ⋙ u(Z)) ⋙ baseOf(Z) ≅ u(W) ⋙ baseOf(W) :=
    CategoryTheory.Functor.isoWhiskerLeft (map r) (sliceExtensionTotalComparisonProjection Z.F) ≪≫
      (sliceExtensionTotalComparisonProjection W.F).symm
  obtain ⟨a, ha⟩ := markedBaseComparison (u(W)) (map r ⋙ u(Z)) (baseOf(W)) (baseOf(Z)) R j p
  refine ⟨a, ?_⟩
  intro y x z h k L
  refine markedTestsReindex (baseOf(W)) (baseOf(Z)) R a (j.app y) (eqToHom h) (eqToHom k) ?_
  rw [ha, Category.assoc]
  change _ ≫ (eqToHom k ≫ eqToHom h.symm) ≫ eqToHom h = _
  rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rfl

end HodgeAtoms.Stack
