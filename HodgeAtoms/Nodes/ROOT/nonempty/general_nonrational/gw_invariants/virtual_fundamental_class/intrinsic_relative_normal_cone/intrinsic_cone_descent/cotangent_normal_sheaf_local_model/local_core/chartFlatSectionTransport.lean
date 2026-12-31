module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartFlatSectionChange.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.module_maps.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartFlatModuleSection.api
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
/-- A transition on flat test sections determines the corresponding
map of étale sections, via the base change of direct images. -/
theorem chartFlatSection_transport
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
    (N : SheafOfModules.{w} (ringCatSheaf (T.over V')))
    (m : (SheafOfModules.overMap (ringCatSheaf T) b).obj M ⟶ N)
    (x : ((Sheaf.moduleDirectImage dat.vA).obj M).val.obj (op B))
    (y : ((Sheaf.moduleDirectImage dat'.vA).obj N).val.obj (op B')) :
    let H := chartSliceModuleDirectImageBaseChangeIso v a b chartMap chartMap' dat dat' hnat
    m.val.app (op W') (M.val.map f.op (chartFlatModuleSection _ _ dat.vA B W ρ M x)) =
      chartFlatModuleSection _ _ dat'.vA B' W' ρ' N y →
    ((H.inv.app M ≫ (Sheaf.moduleDirectImage dat'.vA).map m).val.app (op B'))
      (((Sheaf.moduleDirectImage dat.vA).obj M).val.map g.op x) = y := by
  intro H he
  apply (chartFlatModuleSection_bijective _ _ dat'.vA B' W' ρ' N).1
  refine (chartFlatModuleSection_map _ _ dat'.vA B' W' ρ' m
    ((H.inv.app M).val.app (op B') (((Sheaf.moduleDirectImage dat.vA).obj M).val.map g.op x))).trans ?_
  exact (congrArg (m.val.app (op W')) (chartFlatModuleSection_change v a b chartMap chartMap'
    dat dat' hnat g f c c' ρ ρ' h h' hc M x)).trans he

end HodgeAtoms.Stack.CotangentLocal
