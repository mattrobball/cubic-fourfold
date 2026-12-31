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
theorem markedChartTestIso
    (r : (StackOver.ofSlice W.F W.hF W.hStk).X.toSchPseudofunctor ⟶
      (StackOver.ofSlice Z.F Z.hF Z.hStk).X.toSchPseudofunctor)
    (R : C(W) ⥤ C(Z)) (j : u(W) ⋙ R ≅ map r ⋙ u(Z))
    (a : R.op ⋙ O(Z).obj ≅ O(W).obj)
    (ha : ∀ y, ∃ h : O(Z).obj.obj (op ((map r ⋙ u(Z)).obj y)) =
          O(W).obj.obj (op (u(W).obj y)),
        O(Z).obj.map (j.hom.app y).op ≫ a.hom.app (op (u(W).obj y)) = eqToHom h)
    (y : (StackOver.ofSlice W.F W.hF W.hStk).X.toSchPseudofunctor.CoGrothendieck)
    (q : C(Z)) (hq : (AsSmall.down.obj q).base.left = y.base)
    (τ : (u(Z)).obj ((map r).obj y) ≅ q)
    (hτ : (AsSmall.down.map τ.hom).base.left ≫ eqToHom hq = eqToHom ((map r).obj y).fiber.2) :
    let x := (u(W)).obj y
    let D := Over.post (X := x) R ⋙ Over.map ((j.app y).trans τ).hom
    ∃ c : R ⋙ baseOf(Z) ≅ baseOf(W),
      (∀ x, a.inv.app (op x) ≫ eqToHom (CategoryTheory.Functor.congr_obj
        (markedRingUnderlying Z.F Z.hF Z.site) (op (R.obj x))) =
        eqToHom (CategoryTheory.Functor.congr_obj (markedRingUnderlying W.F W.hF W.site) (op x)) ≫
          (Scheme.Γ ⋙ CommRingCat.uliftFunctor.{1}).map (c.hom.app x).op) ∧
      ∃ i : normalSheafChartTests W.F x y.fiber.2 ≅ D ⋙ normalSheafChartTests Z.F q hq,
        ∀ V : Over x, (i.inv.app V).left = c.hom.app V.left := by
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
  have hmain : c.hom.app ((u(W)).obj y) ≫ eqToHom y.fiber.2 =
      (baseOf(Z)).map (j.hom.app y) ≫ eqToHom ((map r).obj y).fiber.2 := by
    rw [hc y, Category.assoc]
    change _ ≫ (eqToHom ((map r).obj y).fiber.2 ≫ eqToHom y.fiber.2.symm) ≫ eqToHom y.fiber.2 = _
    rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have h2 : (baseOf(Z)).map τ.hom ≫ eqToHom hq = eqToHom ((map r).obj y).fiber.2 := hτ
  have hfin : c.hom.app ((u(W)).obj y) ≫ eqToHom y.fiber.2 =
      (baseOf(Z)).map (((j.app y).trans τ).hom) ≫ eqToHom hq := by
    rw [hmain, Iso.trans_hom, (baseOf(Z)).map_comp, Category.assoc, h2]
    rfl
  refine ⟨c, hring, ?_⟩
  obtain ⟨kiso, hk⟩ := markedTestsReindex (baseOf(W)) (baseOf(Z)) R c
    ((j.app y).trans τ) (eqToHom y.fiber.2) (eqToHom hq) hfin
  refine ⟨kiso.symm, fun V => ?_⟩
  exact hk V

end HodgeAtoms.Stack
