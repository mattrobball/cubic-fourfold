module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.slice.chart_points_match
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.slice.chart_points_match.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartSliceRepresentableComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartSliceRepresentableComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.section_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.slice_section_comparison

/-!
# Matching points from a comparison of represented sheaves on a chart
-/

public section

set_option autoImplicit false
set_option synthInstance.maxSize 512

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u w

/-- The map from a represented sheaf given by a section takes the section of the identity to that section. -/
private theorem transposedSection_eval {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [HasWeakSheafify J (Type w)] {X : C} (G : Sheaf J (Type w)) (p : G.obj.obj (op X)) :
    (((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj X) G).symm (yonedaEquiv.symm p)).hom.app (op X)
      ((toSheafify J (yoneda.obj X)).app (op X) (𝟙 X)) = p := by
  have h : yonedaEquiv ((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj X) G
      (((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj X) G).symm (yonedaEquiv.symm p))) = p := by
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine Eq.trans ?_ h
  rw [Adjunction.homEquiv_unit, yonedaEquiv_comp]
  rfl

/-- A map from a represented sheaf is the one given by its value on the section of the identity. -/
private theorem eq_transposedSection {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [HasWeakSheafify J (Type w)] {X : C} {G : Sheaf J (Type w)}
    (h : (presheafToSheaf J (Type w)).obj (yoneda.obj X) ⟶ G) (p : G.obj.obj (op X))
    (hp : h.hom.app (op X) ((toSheafify J (yoneda.obj X)).app (op X) (𝟙 X)) = p) :
    ((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj X) G).symm (yonedaEquiv.symm p) = h :=
  (bijective_eval_sheafify_yoneda X G).1 ((transposedSection_eval G p).trans hp.symm)

/-- Equal maps of sheaves have equal values on sections. -/
private theorem sheafHom_congr_app {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    {F G : Sheaf J (Type w)} {a b : F ⟶ G} (h : a = b) (X : Cᵒᵖ) (x : F.obj.obj X) :
    a.hom.app X x = b.hom.app X x := by
  rw [h]

variable {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} (U : C) (V : D)
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasWeakSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasWeakSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    (R : Sheaf J CommRingCat.{u + 1}) (T : Sheaf K CommRingCat.{u + 1})
  (v : RingedToposMorphism R T) (rEt : RingedToposMorphism R (R.over U))
  (rFl : RingedToposMorphism T (T.over V)) (vSlice : RingedToposMorphism (R.over U) (T.over V))
  (square : RingedToposMorphism.Iso (rEt.comp vSlice) (v.comp rFl))
  (eEt : rEt.geometric.L ≅ J.overPullback (Type (u + 1)) U)
  (eFl : rFl.geometric.L ≅ K.overPullback (Type (u + 1)) V)

/-- Compatible comparisons of represented sheaves around the square of the slices give matching points. -/
theorem chartPointsMatch_of_isChartSliceRepresentableComparison {B : Over U} {W : Over V}
    (absolute : v.geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj B.left)) ⟶
      (presheafToSheaf K (Type (u + 1))).obj (yoneda.obj W.left)) [IsIso absolute]
    (relative : vSlice.geometric.L.obj ((presheafToSheaf (J.over U) (Type (u + 1))).obj (yoneda.obj B)) ≅
      (presheafToSheaf (K.over V) (Type (u + 1))).obj (yoneda.obj W))
    (h : isChartSliceRepresentableComparison U V B W R T v rEt rFl vSlice square eEt eFl absolute relative)
    (p : (v.geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj B.left))).obj.obj (op W.left))
    (hp : absolute.hom.app (op W.left) p = (toSheafify K (yoneda.obj W.left)).app (op W.left) (𝟙 W.left))
    {W' : Over V} (f : W' ⟶ W) :
    ChartPointsMatch U V R T v rEt rFl vSlice square eEt eFl (B := B) (W := W')
      ((v.geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj B.left))).obj.map f.left.op p)
      ((vSlice.geometric.L.obj ((presheafToSheaf (J.over U) (Type (u + 1))).obj (yoneda.obj B))).obj.map f.op
        (relative.inv.hom.app (op W) ((toSheafify (K.over V) (yoneda.obj W)).app (op W) (𝟙 W)))) := by
  rw [chartPointsMatch_iff]
  have hs := (isChartSliceRepresentableComparison_iff U V B W R T v rEt rFl vSlice square eEt eFl absolute
    relative).1 h
  let YB := (presheafToSheaf J (Type (u + 1))).obj (yoneda.obj B.left)
  let YW := (presheafToSheaf K (Type (u + 1))).obj (yoneda.obj W.left)
  let s₀ := (toSheafify (K.over V) (yoneda.obj W)).app (op W) (𝟙 W)
  let p' := (v.geometric.L.obj YB).obj.map f.left.op p
  have h₁ : ((sheafificationAdjunction (J.over U) (Type (u + 1))).homEquiv _ _).symm
      (yonedaEquiv.symm (sliceIdentityPoint R U rEt eEt B)) =
      chartSliceYonedaProjection J B ≫ eEt.inv.app YB := by
    refine eq_transposedSection _ _ ?_
    refine (congrArg ((eEt.inv.app YB).hom.app (op B)) ((chartSliceYonedaProjection_eval J B).trans
      (sliceIdentityPoint_spec R U rEt eEt B).symm)).trans ?_
    exact sheafHom_congr_app (eEt.hom_inv_id_app YB) (op B) (sliceIdentityPoint R U rEt eEt B)
  -- the common value of the two sides after the isomorphism to the represented sheaf
  have hinj : Function.Injective ((rFl.geometric.L.map absolute ≫ eFl.hom.app YW).hom.app (op W')) := by
    have hi : IsIso ((rFl.geometric.L.map absolute ≫ eFl.hom.app YW).hom.app (op W')) := by
      have : IsIso ((sheafToPresheaf _ _).map (rFl.geometric.L.map absolute ≫ eFl.hom.app YW)) := inferInstance
      exact NatIso.isIso_app_of_isIso ((sheafToPresheaf _ _).map (rFl.geometric.L.map absolute ≫ eFl.hom.app YW)) _
    exact ((isIso_iff_bijective _).1 hi).1
  apply hinj
  have hL : (rFl.geometric.L.map absolute ≫ eFl.hom.app YW).hom.app (op W')
      ((square.toGeometricIso.alpha.hom.app YB).hom.app (op W')
        ((vSlice.geometric.L.map (chartSliceYonedaProjection J B ≫ eEt.inv.app YB)).hom.app (op W')
          ((vSlice.geometric.L.obj ((presheafToSheaf (J.over U) (Type (u + 1))).obj (yoneda.obj B))).obj.map f.op
            (relative.inv.hom.app (op W) s₀)))) =
      YW.obj.map f.left.op ((toSheafify K (yoneda.obj W.left)).app (op W.left) (𝟙 W.left)) := by
    have e₁ := sheafHom_congr_app hs.w (op W) (relative.inv.hom.app (op W) s₀)
    have e₂ : relative.hom.hom.app (op W) (relative.inv.hom.app (op W) s₀) = s₀ :=
      sheafHom_congr_app relative.inv_hom_id (op W) s₀
    have e₃ := (e₁.symm.trans (congrArg ((chartSliceYonedaProjection K W).hom.app (op W)) e₂)).trans
      (chartSliceYonedaProjection_eval K W)
    have e₄ := ConcreteCategory.congr_hom ((vSlice.geometric.L.map (chartSliceYonedaProjection J B ≫
      eEt.inv.app YB) ≫ square.toGeometricIso.alpha.hom.app YB ≫ rFl.geometric.L.map absolute ≫
        eFl.hom.app YW).hom.naturality f.op) (relative.inv.hom.app (op W) s₀)
    exact e₄.trans (congrArg (YW.obj.map f.left.op) e₃)
  have hR : (rFl.geometric.L.map absolute ≫ eFl.hom.app YW).hom.app (op W')
      ((rFl.geometric.L.map (((sheafificationAdjunction K (Type (u + 1))).homEquiv _ _).symm
        (yonedaEquiv.symm p'))).hom.app (op W') (sliceIdentityPoint T V rFl eFl W')) =
      YW.obj.map f.left.op ((toSheafify K (yoneda.obj W.left)).app (op W.left) (𝟙 W.left)) := by
    let k := ((sheafificationAdjunction K (Type (u + 1))).homEquiv _ _).symm (yonedaEquiv.symm p')
    have e₁ : rFl.geometric.L.map k ≫ rFl.geometric.L.map absolute ≫ eFl.hom.app YW =
        eFl.hom.app _ ≫ (K.overPullback (Type (u + 1)) V).map (k ≫ absolute) := by
      rw [← Category.assoc, ← Functor.map_comp]
      exact eFl.hom.naturality _
    have e₂ := sheafHom_congr_app e₁ (op W')
      (sliceIdentityPoint T V rFl eFl W')
    refine e₂.trans ?_
    refine (congrArg ((k ≫ absolute).hom.app (op W'.left)) (sliceIdentityPoint_spec T V rFl eFl W')).trans ?_
    refine (congrArg (absolute.hom.app (op W'.left)) (transposedSection_eval _ p')).trans ?_
    exact (ConcreteCategory.congr_hom (absolute.hom.naturality f.left.op) p).trans (congrArg (((presheafToSheaf K (Type (u + 1))).obj (yoneda.obj W.left)).obj.map f.left.op) hp)
  refine Eq.trans ?_ (hL.trans hR.symm)
  exact congrArg (fun k => (rFl.geometric.L.map absolute ≫ eFl.hom.app YW).hom.app (op W')
      ((square.toGeometricIso.alpha.hom.app YB).hom.app (op W') ((vSlice.geometric.L.map k).hom.app (op W')
          ((vSlice.geometric.L.obj ((presheafToSheaf (J.over U) (Type (u + 1))).obj (yoneda.obj B))).obj.map f.op
            (relative.inv.hom.app (op W) s₀))))) h₁

end HodgeAtoms.Stack
