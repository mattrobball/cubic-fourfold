module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.slice_section_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.section_comparison
public section

namespace HodgeAtoms.Stack.CotangentLocal

open CategoryTheory Opposite Limits

universe w t s

set_option quotPrecheck false in
local notation "ŷ(" J ", " X ")" => (presheafToSheaf J (Type _)).obj (yoneda.obj X)

set_option quotPrecheck false in
local notation "δ(" J ", " X ")" =>
  ((sheafificationAdjunction J (Type _)).unit.app (yoneda.obj X)).app (op X) (𝟙 X)

/-- An arrow of tests over a change of slice induces a map of represented
sheaves compatible with both the tautological section and the projection. -/
theorem chartSliceProjection_change {C : Type w} [SmallCategory C] (J : GrothendieckTopology C)
    [HasWeakSheafify J (Type w)] {U U' : C} (a : U' ⟶ U)
    [HasWeakSheafify (J.over U) (Type w)] [HasWeakSheafify (J.over U') (Type w)]
    {B : Over U} {B' : Over U'} (g : (Over.map a).obj B' ⟶ B) :
    let P := (Over.map a).sheafPushforwardContinuous (Type w) (J.over U') (J.over U)
    ∃ k : ŷ(J.over U', B') ⟶ P.obj ŷ(J.over U, B),
      k.hom.app (op B') δ(J.over U', B') =
        (ŷ(J.over U, B)).obj.map g.op δ(J.over U, B) ∧
      k ≫ P.map (chartSliceYonedaProjection J B) =
        chartSliceYonedaProjection J B' ≫ P.map ((J.overPullback (Type w) U).map
          ((presheafToSheaf J (Type w)).map (yoneda.map g.left))) := by
  intro P
  obtain ⟨k, hk⟩ := (bijective_eval_sheafify_yoneda B' (P.obj ŷ(J.over U, B))).2
    ((ŷ(J.over U, B)).obj.map g.op δ(J.over U, B))
  refine ⟨k, hk, (bijective_eval_sheafify_yoneda B' _).1 ?_⟩
  refine (congrArg ((chartSliceYonedaProjection J B).hom.app (op ((Over.map a).obj B'))) hk).trans ?_
  refine (ConcreteCategory.congr_hom ((chartSliceYonedaProjection J B).hom.naturality g.op)
    δ(J.over U, B)).trans ?_
  refine (congrArg _ (chartSliceYonedaProjection_eval J B)).trans ?_
  refine Eq.trans ?_ (congrArg (((presheafToSheaf J (Type w)).map (yoneda.map g.left)).hom.app
    (op B'.left)) (chartSliceYonedaProjection_eval J B')).symm
  have h := eval_sheafify_yoneda_map g.left (𝟙 ŷ(J, B.left))
  rw [Category.comp_id] at h
  exact h.symm

end HodgeAtoms.Stack.CotangentLocal
