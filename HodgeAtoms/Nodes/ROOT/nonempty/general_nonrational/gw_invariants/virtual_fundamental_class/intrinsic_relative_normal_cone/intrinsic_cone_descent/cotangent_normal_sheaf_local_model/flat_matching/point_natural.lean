module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartSliceRepresentableComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartSliceRepresentableComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_counit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.section_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.slice_diagrams
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.slice_section_comparison
public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite Limits

universe w t s

/-- Inverse images of tautological sections under compatible relative comparisons
are natural when the absolute comparisons commute with the underlying maps. -/
theorem chartSliceComparison_natural
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {U : C} {V : D} {B B' : Over U} {W W' : Over V}
    [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)]
    [HasWeakSheafify (J.over U) (Type w)] [HasWeakSheafify (K.over V) (Type w)]
    {R : Sheaf J CommRingCat.{w}} {T : Sheaf K CommRingCat.{w}}
    {v : Sheaf.RingedToposMorphism R T}
    {rEt : Sheaf.RingedToposMorphism R (R.over U)}
    {rFl : Sheaf.RingedToposMorphism T (T.over V)}
    {vU : Sheaf.RingedToposMorphism (R.over U) (T.over V)}
    {square : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp rEt vU) (Sheaf.RingedToposMorphism.comp v rFl)}
    {e : rEt.geometric.L ≅ J.overPullback (Type w) U}
    {l : rFl.geometric.L ≅ K.overPullback (Type w) V}
    {a : v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj B.left)) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj W.left)}
    {a' : v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj B'.left)) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj W'.left)}
    {ρ : vU.geometric.L.obj ((presheafToSheaf (J.over U) (Type w)).obj (yoneda.obj B)) ≅
      (presheafToSheaf (K.over V) (Type w)).obj (yoneda.obj W)}
    {ρ' : vU.geometric.L.obj ((presheafToSheaf (J.over U) (Type w)).obj (yoneda.obj B')) ≅
      (presheafToSheaf (K.over V) (Type w)).obj (yoneda.obj W')}
    (g : B' ⟶ B) (f : W' ⟶ W)
    (h : isChartSliceRepresentableComparison U V B W R T v rEt rFl vU square e l a ρ)
    (h' : isChartSliceRepresentableComparison U V B' W' R T v rEt rFl vU square e l a' ρ')
    (ha : v.geometric.L.map ((presheafToSheaf J (Type w)).map (yoneda.map g.left)) ≫ a =
      a' ≫ (presheafToSheaf K (Type w)).map (yoneda.map f.left))
    (t : ⊤_ (Sheaf (K.over V) (Type w)) ⟶
      (K.overPullback (Type w) V).obj ((presheafToSheaf K (Type w)).obj (yoneda.obj V)))
    (ht : ∀ (A : Over V) x, t.hom.app (op A) x =
      (toSheafify K (yoneda.obj V)).app (op A.left) A.hom) :
    (vU.geometric.L.obj ((presheafToSheaf (J.over U) (Type w)).obj (yoneda.obj B))).obj.map f.op
      (ρ.inv.hom.app (op W) ((toSheafify (K.over V) (yoneda.obj W)).app (op W) (𝟙 W))) =
    (vU.geometric.L.map ((presheafToSheaf (J.over U) (Type w)).map (yoneda.map g))).hom.app
      (op W') (ρ'.inv.hom.app (op W')
        ((toSheafify (K.over V) (yoneda.obj W')).app (op W') (𝟙 W'))) := by
  have hn := slice_comparison_natural e l square.toGeometricIso.alpha a a' _ _ ha
    (chartSliceYonedaProjection J B) (chartSliceYonedaProjection J B')
    (chartSliceYonedaProjection K W) (chartSliceYonedaProjection K W')
    ρ.hom ρ'.hom
    ((isChartSliceRepresentableComparison_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp h).w
    ((isChartSliceRepresentableComparison_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp h').w
    _ _ (chartSliceYonedaProjection_natural J g) (chartSliceYonedaProjection_natural K f)
  have hc := (chartSliceYonedaProjection_isPullback K W t ht).hom_ext hn (terminal.hom_ext _ _)
  have hi : (presheafToSheaf (K.over V) (Type w)).map (yoneda.map f) ≫ ρ.inv =
      ρ'.inv ≫ vU.geometric.L.map ((presheafToSheaf (J.over U) (Type w)).map (yoneda.map g)) := by
    rw [← cancel_mono ρ.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, hc, Iso.inv_hom_id_assoc]
  refine (eval_sheafify_yoneda_map f ρ.inv).symm.trans ?_
  rw [hi]
  rfl

end HodgeAtoms.Stack
