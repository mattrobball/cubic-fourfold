module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.tests_reindex
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.slice_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.point_j_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalSheafChartTests
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.ring_underlying.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.ring_over_base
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
/-- Over a corresponding pair of flat points of two marked slices the
reindexing preserves both the rings and the tests over the common underlying scheme. -/
theorem markedRingTests
    (r : (StackOver.ofSlice W.F W.hF W.hStk).X.toSchPseudofunctor ⟶
      (StackOver.ofSlice Z.F Z.hF Z.hStk).X.toSchPseudofunctor)
    (R : C(W) ⥤ C(Z)) (j : u(W) ⋙ R ≅ map r ⋙ u(Z))
    (a : R.op ⋙ O(Z).obj ≅ O(W).obj)
    (ha : ∀ y, ∃ h : O(Z).obj.obj (op ((map r ⋙ u(Z)).obj y)) =
          O(W).obj.obj (op (u(W).obj y)),
        O(Z).obj.map (j.hom.app y).op ≫ a.hom.app (op (u(W).obj y)) = eqToHom h) :
    ∃ c : R ⋙ baseOf(Z) ≅ baseOf(W),
      (∀ x, a.inv.app (op x) ≫ eqToHom (CategoryTheory.Functor.congr_obj
        (markedRingUnderlying Z.F Z.hF Z.site) (op (R.obj x))) =
        eqToHom (CategoryTheory.Functor.congr_obj (markedRingUnderlying W.F W.hF W.site) (op x)) ≫
          (Scheme.Γ ⋙ CommRingCat.uliftFunctor.{1}).map (c.hom.app x).op) ∧ ∀ y,
      let x := (u(W)).obj y
      let z := (u(Z)).obj ((map r).obj y)
      let h : (AsSmall.down.obj x).base.left = y.base := y.fiber.2
      let k : (AsSmall.down.obj z).base.left = y.base := ((map r).obj y).fiber.2
      let L := (Over.post (X := x) R) ⋙ Over.map (j.hom.app y)
      ∃ e : L ⋙ normalSheafChartTests Z.F z k ≅ normalSheafChartTests W.F x h,
        ∀ V : Over x, (e.hom.app V).left = c.hom.app V.left := by
  have : (u(W)).IsEquivalence := sliceExtensionTotalComparison_comp_AsSmall_up_isEquivalence W.F
  let p : (map r ⋙ u(Z)) ⋙ baseOf(Z) ≅ u(W) ⋙ baseOf(W) :=
    CategoryTheory.Functor.isoWhiskerLeft (map r) (sliceExtensionTotalComparisonProjection Z.F) ≪≫
      (sliceExtensionTotalComparisonProjection W.F).symm
  have hp : ∀ y, ∃ h : (baseOf(Z)).obj ((map r ⋙ u(Z)).obj y) = (baseOf(W)).obj (u(W).obj y),
      p.hom.app y = eqToHom h := by
    intro y
    let k := ((map r).obj y).fiber.2
    let h := y.fiber.2
    refine ⟨k.trans h.symm, ?_⟩
    exact eqToHom_trans k h.symm
  obtain ⟨c, hc, hring⟩ := markedRingOverBase (u(W)) (map r ⋙ u(Z)) (baseOf(W)) (baseOf(Z))
    R j p _ _ _ (markedRingUnderlying W.F W.hF W.site) (markedRingUnderlying Z.F Z.hF Z.site) a ha hp
  refine ⟨c, hring, ?_⟩
  intro y x z h k L
  refine markedTestsReindex (baseOf(W)) (baseOf(Z)) R c (j.app y) (eqToHom h) (eqToHom k) ?_
  rw [hc, Category.assoc]
  change _ ≫ (eqToHom k ≫ eqToHom h.symm) ≫ eqToHom h = _
  rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rfl

end HodgeAtoms.Stack
