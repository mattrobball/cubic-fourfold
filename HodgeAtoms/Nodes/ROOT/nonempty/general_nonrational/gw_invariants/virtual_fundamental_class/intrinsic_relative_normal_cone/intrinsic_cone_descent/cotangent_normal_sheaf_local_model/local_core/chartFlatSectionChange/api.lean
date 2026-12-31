module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.chart_slice_module_direct_image_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartFlatModuleSection
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartFlatModuleSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartSliceRepresentableComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartSliceComparisonTransition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartSliceComparisonChange
open TauCeti.SheafOfModules (ringCatSheaf)
public section

namespace HodgeAtoms.Stack.CotangentLocal

open CategoryTheory Opposite Limits

universe w t s

set_option quotPrecheck false in
local notation "ŷ(" J ", " X ")" => (presheafToSheaf J (Type _)).obj (yoneda.obj X)

set_option quotPrecheck false in
local notation "δ(" J ", " X ")" =>
  ((sheafificationAdjunction J (Type _)).unit.app (yoneda.obj X)).app (op X) (𝟙 X)
set_option backward.isDefEq.respectTransparency false in
/-- The inverse of the chart base change acts on represented sections
by restriction along the arrow of flat tests. -/
theorem chartFlatModuleSection_change
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)]
    {R : Sheaf J CommRingCat.{w}} {T : Sheaf K CommRingCat.{w}}
    (v : Sheaf.RingedToposMorphism R T)
    {U U' : C} {V V' : D}
    (a : U' ⟶ U) (b : V' ⟶ V)
    (chartMap : v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj V))
    (chartMap' : v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U')) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj V'))
    [IsIso chartMap] [IsIso chartMap']
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U') AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V') AddCommGrpCat.{w}]
    [(J.over U').WEqualsLocallyBijective AddCommGrpCat.{w}]
    [(K.over V').WEqualsLocallyBijective AddCommGrpCat.{w}]
    (dat : ChartSliceData R T v U V chartMap)
    (dat' : ChartSliceData R T v U' V' chartMap')
    (hnat : v.geometric.L.map ((presheafToSheaf J (Type w)).map (yoneda.map a)) ≫
        chartMap = chartMap' ≫
        (presheafToSheaf K (Type w)).map (yoneda.map b))
    {B : Over U} {B' : Over U'} {W : Over V} {W' : Over V'}
    (g : (Over.map a).obj B' ⟶ B) (f : (Over.map b).obj W' ⟶ W)
    (c : v.geometric.L.obj ŷ(J, B.left) ⟶ ŷ(K, W.left))
    (c' : v.geometric.L.obj ŷ(J, B'.left) ⟶ ŷ(K, W'.left))
    (ρ : dat.vA.geometric.L.obj ŷ(J.over U, B) ≅ ŷ(K.over V, W))
    (ρ' : dat'.vA.geometric.L.obj ŷ(J.over U', B') ≅ ŷ(K.over V', W'))
    (h : isChartSliceRepresentableComparison U V B W R T v dat.rEt dat.rFl dat.vA
      dat.square dat.eEt dat.eFl c ρ)
    (h' : isChartSliceRepresentableComparison U' V' B' W' R T v dat'.rEt dat'.rFl dat'.vA
      dat'.square dat'.eEt dat'.eFl c' ρ')
    (hc : v.geometric.L.map ((presheafToSheaf J (Type w)).map (yoneda.map g.left)) ≫ c =
      c' ≫ (presheafToSheaf K (Type w)).map (yoneda.map f.left))
    (M : SheafOfModules.{w} (ringCatSheaf (T.over V)))
    (x : ((Sheaf.moduleDirectImage dat.vA).obj M).val.obj (op B)) :
    let H := chartSliceModuleDirectImageBaseChangeIso v a b chartMap chartMap' dat dat' hnat
    chartFlatModuleSection _ _ dat'.vA B' W' ρ' ((SheafOfModules.overMap (ringCatSheaf T) b).obj M)
      ((H.inv.app M).val.app (op B') (((Sheaf.moduleDirectImage dat.vA).obj M).val.map g.op x)) =
      M.val.map f.op (chartFlatModuleSection _ _ dat.vA B W ρ M x) := by
  intro H
  obtain ⟨ν, hν, hm⟩ := chartSliceModuleDirectImageBaseChangeIso_spec v a b chartMap chartMap' dat dat' hnat
  let M₀ := (SheafOfModules.toSheaf (ringCatSheaf (T.over V)) ⋙
    sheafCompose (K.over V) (forget AddCommGrpCat.{w})).obj M
  have hs := chartSliceComparison_transition v a b chartMap chartMap' dat dat'
    g f c c' ρ ρ' h h' hc ν hν M₀ x
  dsimp only at hs
  rw [← hm M] at hs
  simp only [chartFlatModuleSection, eqToIso.hom, eqToHom_refl]
  exact hs

end HodgeAtoms.Stack.CotangentLocal
