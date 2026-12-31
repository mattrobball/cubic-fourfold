module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_functors_are_inverse
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import Mathlib.CategoryTheory.Sites.CoverLifting

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- For a Deligne-Mumford stack `X` in universe `u` and an étale chart `Z` of `X`,
the slice-module transport functor `normalChartSliceModules hX Z` is an equivalence
of categories. -/
@[blueprint "normal_chart_slice_modules_is_equivalence_general"]
theorem normalChartSliceModules_isEquivalence_general {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X)
    (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    (normalChartSliceModules hX Z).IsEquivalence := by
  let R_X := structureSheafCommRing X.toSchPseudofunctor
  let U_Z := (ofAlgSpace Z.V).toSchPseudofunctor
  let R_Z := structureSheafCommRing U_Z
  let J_X := etaleTopology X.toSchPseudofunctor
  let J_Z := etaleTopology U_Z
  let hInv := sliceSiteInverse hX Z
  let eSlice : AlgebraicSpaceEtaleObject U_Z ≌ Over Z :=
    CategoryTheory.Equivalence.mk (sliceChartFunctor hX Z) (sliceForgetFunctor hX Z)
      hInv.choose.symm hInv.choose_spec.choose
  have : (sliceChartFunctor hX Z).IsDenseSubsite J_Z (J_X.over Z) :=
    sliceChartDense hX Z
  have : eSlice.functor.IsContinuous J_Z (J_X.over Z) :=
    inferInstanceAs ((sliceChartFunctor hX Z).IsContinuous J_Z (J_X.over Z))
  have : eSlice.functor.IsCocontinuous J_Z (J_X.over Z) :=
    inferInstanceAs ((sliceChartFunctor hX Z).IsCocontinuous J_Z (J_X.over Z))
  have : eSlice.inverse.IsContinuous (J_X.over Z) J_Z :=
    eSlice.toAdjunction.isContinuous_of_isCocontinuous J_Z (J_X.over Z)
  let φ₃ : ringCatSheaf R_Z ⟶
      (eSlice.functor.sheafPushforwardContinuous RingCat.{u + 1} J_Z (J_X.over Z)).obj
        (ringCatSheaf (R_X.over Z)) :=
    (sheafCompose J_Z (forget₂ CommRingCat RingCat.{u + 1})).map
      (normalChartSliceStructureIso hX Z).inv
  have : IsIso φ₃ :=
    Functor.map_isIso (sheafCompose J_Z (forget₂ CommRingCat RingCat.{u + 1}))
      (normalChartSliceStructureIso hX Z).inv
  let adj := eSlice.toAdjunction
  let shAdj := adj.sheafPushforwardContinuous (E := RingCat.{u + 1}) J_Z (J_X.over Z)
  let ψ₃ := shAdj.unit.app (ringCatSheaf (R_X.over Z)) ≫
    (eSlice.inverse.sheafPushforwardContinuous RingCat.{u + 1} (J_X.over Z) J_Z).map (inv φ₃)
  have H₁ : Functor.whiskerRight (NatTrans.op eSlice.counit) (ringCatSheaf (R_X.over Z)).obj =
      ψ₃.hom ≫ eSlice.inverse.op.whiskerLeft φ₃.hom := by
    ext U' : 2
    simp [ψ₃, shAdj, adj, Adjunction.sheafPushforwardContinuous_unit_app_hom_app]
  have H₂ : φ₃.hom ≫ eSlice.functor.op.whiskerLeft ψ₃.hom ≫
      Functor.whiskerRight (NatTrans.op eSlice.unit) (ringCatSheaf R_Z).obj =
      𝟙 (ringCatSheaf R_Z).obj := by
    ext U' : 2
    have hn : ((inv φ₃).hom.app (op (eSlice.inverse.obj (eSlice.functor.obj (Opposite.unop U'))))) ≫
        (ringCatSheaf (R_Z)).obj.map (eSlice.unit.app (Opposite.unop U')).op =
        (ringCatSheaf (R_X.over Z)).obj.map (eSlice.functor.map (eSlice.unit.app (Opposite.unop U'))).op ≫
          (inv φ₃).hom.app U' :=
      ((inv φ₃).hom.naturality (eSlice.unit.app (Opposite.unop U')).op).symm
    have htri : eSlice.functor.map (eSlice.unit.app (Opposite.unop U')) ≫
        adj.counit.app (eSlice.functor.obj (Opposite.unop U')) = 𝟙 _ :=
      adj.left_triangle_components _
    dsimp only [Functor.id_obj] at htri
    change φ₃.hom.app U' ≫
        ((ringCatSheaf (R_X.over Z)).obj.map (adj.counit.app (eSlice.functor.obj (Opposite.unop U'))).op ≫
          (inv φ₃).hom.app (op (eSlice.inverse.obj (eSlice.functor.obj (Opposite.unop U'))))) ≫
        (ringCatSheaf (R_Z)).obj.map (eSlice.unit.app (Opposite.unop U')).op = 𝟙 _
    have hid : (ringCatSheaf (R_X.over Z)).obj.map
        (eSlice.functor.map (eSlice.unit.app (Opposite.unop U')) ≫
          adj.counit.app (eSlice.functor.obj (Opposite.unop U'))).op =
        𝟙 ((ringCatSheaf (R_X.over Z)).obj.obj (op (eSlice.functor.obj (Opposite.unop U')))) := by
      rw [htri]
      exact (ringCatSheaf (R_X.over Z)).obj.map_id (op (eSlice.functor.obj (Opposite.unop U')))
    rw [Category.assoc, hn, ← Category.assoc ((ringCatSheaf (R_X.over Z)).obj.map _),
      ← CategoryTheory.Functor.map_comp, ← op_comp]
    erw [hid, Category.id_comp]
    exact congrArg (fun m => m.hom.app U') (IsIso.hom_inv_id φ₃)
  exact (SheafOfModules.pushforwardPushforwardEquivalence eSlice φ₃ ψ₃ H₁ H₂).isEquivalence_functor

end HodgeAtoms.Stack
