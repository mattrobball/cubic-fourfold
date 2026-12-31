module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.module_pullback_point_value_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.identity_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_values
public section
namespace HodgeAtoms.Stack.CotangentLocal
open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Sheaf.RingedToposMorphism
open Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
universe u
set_option backward.isDefEq.respectTransparency false in
/-- Transport across the square of two ring maps commutes with taking
the tautological section on each of the unchanged sites. -/
theorem ringMapSquarePoint {D D' : Type (u+1)} [SmallCategory D] [SmallCategory D']
    {J : GrothendieckTopology D} {K : GrothendieckTopology D'}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    {B C : Sheaf J CommRingCat.{u+1}} {B' C' : Sheaf K CommRingCat.{u+1}}
    (β : B ⟶ C) (β' : B' ⟶ C') (g : RingedToposMorphism C C')
    (b : (ringedInverseImage g.geometric).obj B ⟶ B') :
    let f : RingedToposMorphism B B' := ⟨g.geometric, b⟩
    let p : RingedToposMorphism B C' := ⟨g.geometric, b ≫ β'⟩
    let i := ringedToposMorphismOfRingMap β
    let j := ringedToposMorphismOfRingMap β'
    ∀ (σ : RingedToposMorphism.Iso p (i.comp g)) (τ : RingedToposMorphism.Iso p (f.comp j)),
    σ.toGeometricIso.alpha = (Functor.leftUnitor g.geometric.L).symm →
    τ.toGeometricIso.alpha = (Functor.rightUnitor g.geometric.L).symm →
    ∀ (M : SheafOfModules.{u+1} (ringCatSheaf B)) {V : D} {U : D'}
      (q : (g.geometric.L.obj ((presheafToSheaf J (Type (u+1))).obj
        (yoneda.obj V))).obj.obj (op U)) (m : M.val.obj (op V)),
    let v := ((sheafificationAdjunction J (Type (u+1))).unit.app (yoneda.obj V)).app (op V) (𝟙 V)
    let r := ((sheafificationAdjunction K (Type (u+1))).unit.app (yoneda.obj U)).app (op U) (𝟙 U)
    let e := ((modulePullbackTwoIso σ).trans (modulePullbackCompIso i g)).symm.trans
      ((modulePullbackTwoIso τ).trans (modulePullbackCompIso f j))
    ((e.hom.app M).val.app (op U)).hom (modulePullbackPointValue g _ q
      (modulePullbackPointValue i M v m)) =
      modulePullbackPointValue j _ r (modulePullbackPointValue f M q m) := by
  intro f p i j σ τ hσ hτ M V U q m v r e
  let Y := (presheafToSheaf J (Type (u+1))).obj (yoneda.obj V)
  have hv : ((sheafificationAdjunction J (Type (u+1))).homEquiv _ Y).symm
      (yonedaEquiv.symm v) = 𝟙 Y := by
    apply (Equiv.symm_apply_eq _).mpr
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id]
    rfl
  have hl := modulePullbackPointValue_compIso_inv i g M (V := V) (U := V) v q m
  have hr := modulePullbackPointValue_compIso f j M (V := V) (U := U) (X := U) q r m
  have sl := modulePullbackPointValue_twoIso_inv σ M (V := V) (U := U) q m
  have sr := modulePullbackPointValue_twoIso τ M (V := V) (U := U) q m
  have el : (g.geometric.L.map (((sheafificationAdjunction J (Type (u+1))).homEquiv _ Y).symm
      (yonedaEquiv.symm v))).hom.app (op U) q =
      (σ.toGeometricIso.alpha.hom.app Y).hom.app (op U) q := by
    rw [hv, CategoryTheory.Functor.map_id, hσ]
    rfl
  have er : (j.geometric.L.map (((sheafificationAdjunction K (Type (u+1))).homEquiv _
      (g.geometric.L.obj Y)).symm (yonedaEquiv.symm q))).hom.app (op U) r =
      (τ.toGeometricIso.alpha.hom.app Y).hom.app (op U) q := by
    rw [hτ]
    exact sheafifiedYoneda_symm_tautological (g.geometric.L.obj Y) q
  have hl₁ := hl.trans (congrArg (fun z => modulePullbackPointValue (i.comp g) M (W := V) (U := U) z m) el)
  have hr₁ := (congrArg (fun z => modulePullbackPointValue (f.comp j) M (W := V) (U := U) z m) er).symm
  simp only [e, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, NatTrans.comp_app,
    SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  rw [hl₁, sl, sr, hr₁, hr]
end HodgeAtoms.Stack.CotangentLocal
