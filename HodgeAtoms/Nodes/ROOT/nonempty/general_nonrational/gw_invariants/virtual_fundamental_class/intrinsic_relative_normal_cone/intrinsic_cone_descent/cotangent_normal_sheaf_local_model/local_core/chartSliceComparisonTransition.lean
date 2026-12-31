module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.chart_slice_module_direct_image_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartFlatModuleSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartSliceRepresentableComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartSliceRepresentableComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_counit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartSliceSectionChange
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
/-- A transition between chart slices acts on the sections of a direct image by restriction to the flat test. -/
theorem chartSliceComparison_transition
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
    (ν : (Over.map a).sheafPushforwardContinuous (Type w) (J.over U') (J.over U) ⋙
        dat'.vA.geometric.L ⟶
      dat.vA.geometric.L ⋙
        (Over.map b).sheafPushforwardContinuous (Type w) (K.over V') (K.over V))
      (hν : ∀ Y, ν.app (dat.rEt.geometric.L.obj Y) =
        dat'.vA.geometric.L.map
          (((Over.map a).sheafPushforwardContinuous (Type w) (J.over U') (J.over U)).map
            (dat.eEt.hom.app Y) ≫ dat'.eEt.inv.app Y) ≫
        dat'.square.toGeometricIso.alpha.hom.app Y ≫
        dat'.eFl.hom.app (v.geometric.L.obj Y) ≫
        ((Over.map b).sheafPushforwardContinuous (Type w) (K.over V') (K.over V)).map
          (dat.eFl.inv.app (v.geometric.L.obj Y)) ≫
        ((Over.map b).sheafPushforwardContinuous (Type w) (K.over V') (K.over V)).map
          (inv (dat.square.toGeometricIso.alpha.hom.app Y))) :
    let Q := (Over.map b).sheafPushforwardContinuous (Type w) (K.over V') (K.over V)
    ∀ (M : Sheaf (K.over V) (Type w)) (x : (dat.vA.geometric.R.obj M).obj.obj (op B)),
    let z := dat'.vA.geometric.adj.homEquiv _ _
      (ν.app (dat.vA.geometric.R.obj M) ≫ Q.map (dat.vA.geometric.adj.counit.app M))
    evaluateDirectImageSection dat'.vA.geometric (F := Q.obj M) (ρ'.inv.hom.app (op W') δ(K.over V', W'))
        (z.hom.app (op B') ((dat.vA.geometric.R.obj M).obj.map g.op x)) =
      M.obj.map f.op (evaluateDirectImageSection dat.vA.geometric (F := M)
        (ρ.inv.hom.app (op W) δ(K.over V, W)) x) := by
  intro Q M x
  obtain ⟨k, hk, hkp⟩ := chartSliceProjection_change J a g
  obtain ⟨l, hl, hlp⟩ := chartSliceProjection_change K b f
  let Q := (Over.map b).sheafPushforwardContinuous (Type w) (K.over V') (K.over V)
  have hp := chartSliceYonedaProjection_isPullback K W
    (dat.tFl ≫ dat.eFl.hom.app ŷ(K, V)) dat.hTautFl
  have : Mono (chartSliceYonedaProjection K W) :=
    ⟨fun _ _ hh => hp.hom_ext hh (terminal.hom_ext _ _)⟩
  have he := chartSliceComparison_change
    (P := (Over.map a).sheafPushforwardContinuous (Type w) (J.over U') (J.over U)) (Q := Q) dat.eEt dat.eFl dat'.eEt dat'.eFl
    dat.square.toGeometricIso.alpha dat'.square.toGeometricIso.alpha ν c c' _ _ hc
    (chartSliceYonedaProjection J B) (chartSliceYonedaProjection J B')
    (chartSliceYonedaProjection K W) (chartSliceYonedaProjection K W') ρ.hom ρ'.hom
    ((isChartSliceRepresentableComparison_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp h).w
    ((isChartSliceRepresentableComparison_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp h').w
    k l hkp hlp (by rw [hν]; simp only [NatIso.inv_hom_app]; rfl)
  exact chartSliceSection_change a b dat.vA.geometric dat'.vA.geometric g f ρ ρ'
    ν k l hk hl ((cancel_mono (Q.map (chartSliceYonedaProjection K W))).mp he) M x

end HodgeAtoms.Stack.CotangentLocal
