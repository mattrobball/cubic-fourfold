module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_wrap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_restrict_chart_functor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_transport_linear
import StacksFrontier.AlgebraicGeometry.Spaces.Pushouts.ThickeningPushoutModuleCharts
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PowerPresentationSequences

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

set_option autoImplicit false

universe u

variable {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
  (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))

set_option allowUnsafeReducibility true in
attribute [local reducible] HodgeAtoms.dmModulePullback

/-- The pullback of a module to a chart is its chart restriction. -/
private noncomputable def chartRestrictionIso (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    (etalePullback (Y := ofAlgSpace W.V) hX (algebraicSpace_isDeligneMumford W.V) W.v).obj M ≅
      (restrictChartFunctor hX W).obj M :=
  (eqToIso (restrictChartFunctor_eq hX W).symm).app M

/-- A section over a chart `V`, as a section over `V` of the pullback along a chart map
`k : V ⟶ W` of the restriction to `W`. -/
noncomputable def chartPostSection {V W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (k : V ⟶ W) (x : ↥(M.val.obj (op V))) :
    chartSections ((spModPbDef (A := V.V) (B := W.V) k.φ).obj ((restrictChartFunctor hX W).obj M)) :=
  chartWrap (chartRestrictionIso hX M W) rfl
    (ofEtaleSection k.φ ((etalePullback (Y := ofAlgSpace W.V) hX
        (algebraicSpace_isDeligneMumford W.V) W.v).obj M)
      ((etaleCellIso (Y := ofAlgSpace W.V) (P := ofAlgSpace V.V) hX
        (algebraicSpace_isDeligneMumford W.V) (algebraicSpace_isDeligneMumford V.V) W.v
        (Pseudofunctor.ofPresheafMap k.φ.hom) k.iso M).hom.val.app (op (identityChart V.V))
        (etaleSectionPullbackPub (X' := ofAlgSpace V.V) V.v hX
          (algebraicSpace_isDeligneMumford V.V) M V (identityChart V.V)
          (chartIdentityPair hX V) x)))

/-- Sections over a chart `c` of a pullback along `aug`, as sections of the pullback of the
chart restriction to `W` along the space map `q` of a section pair. -/
noncomputable def chartSectionValue (aug : StackInGroupoids.Hom Y X)
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {c : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
    (s : (sectionPairPresheaf aug W hX hY).obj (op c)) {q : c.V ⟶ W.V} (hq : s.1 = q)
    (y : ↥(((etalePullback hX hY aug).obj M).val.obj (op c))) :
    chartSections ((spModPbDef q).obj ((restrictChartFunctor hX W).obj M)) :=
  chartWrap (chartRestrictionIso hX M W) hq (chartTransport hX hY aug s M y)

variable (aug : StackInGroupoids.Hom Y X)
  {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
  {c : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}

theorem chartSectionValue_bijective
    (s : (sectionPairPresheaf aug W hX hY).obj (op c)) {q : c.V ⟶ W.V} (hq : s.1 = q) :
    Function.Bijective (chartSectionValue hX hY M aug s hq) := by
  have h := (chartWrap_bijective (chartRestrictionIso hX M W) hq).comp
    (chartTransport_bijective hX hY aug s M)
  refine (congrArg Function.Bijective (funext fun y => ?_)).mp h
  rw [chartSectionValue]
  rfl

theorem chartSectionValue_add
    (s : (sectionPairPresheaf aug W hX hY).obj (op c)) {q : c.V ⟶ W.V} (hq : s.1 = q)
    (y w : ↥(((etalePullback hX hY aug).obj M).val.obj (op c))) :
    chartSectionValue hX hY M aug s hq (y + w) =
      chartSectionValue hX hY M aug s hq y + chartSectionValue hX hY M aug s hq w := by
  unfold chartSectionValue
  rw [chartTransport_add]
  exact chartWrap_add _ _ _ _

theorem chartSectionValue_smul
    (s : (sectionPairPresheaf aug W hX hY).obj (op c)) {q : c.V ⟶ W.V} (hq : s.1 = q)
    (g : globalFunctions c.V.obj)
    (y : ↥(((etalePullback hX hY aug).obj M).val.obj (op c))) :
    chartSectionValue hX hY M aug s hq (chartRingSection Y c g • y) =
      chartFunction c.V g • chartSectionValue hX hY M aug s hq y := by
  unfold chartSectionValue
  rw [chartTransport_smul]
  exact chartWrap_smul _ _ _ _

/-- The value of a pulled-back section is the pullback of its chart restriction. -/
theorem chartSectionValue_pullback
    (s : (sectionPairPresheaf aug W hX hY).obj (op c)) {q : c.V ⟶ W.V} (hq : s.1 = q)
    (x : ↥(M.val.obj (op W))) :
    chartSectionValue hX hY M aug s hq (etaleSectionPullbackPub aug hX hY M W c s x) =
      spSectionPullbackDef q (chartRestrictionSectionEquiv hX W M x) := by
  unfold chartSectionValue
  rw [chartTransport_pullback, chartRestrictionSectionEquiv_apply, sectionEquivOfIso_apply]
  exact chartWrap_pullback _ _ _

/-- The value of a restricted section is the restriction of its value. -/
theorem chartSectionValue_restrict {c' : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
    (d : c' ⟶ c) (s : (sectionPairPresheaf aug W hX hY).obj (op c))
    (s' : (sectionPairPresheaf aug W hX hY).obj (op c'))
    (hs : s' = (sectionPairPresheaf aug W hX hY).map d.op s)
    {q : c.V ⟶ W.V} (hq : s.1 = q) {q' : c'.V ⟶ W.V} (hq' : s'.1 = q') (hd : d.φ ≫ q = q')
    (y : ↥(((etalePullback hX hY aug).obj M).val.obj (op c))) :
    chartSectionValue hX hY M aug s' hq' (((etalePullback hX hY aug).obj M).val.map d.op y) =
      spCompApp ((restrictChartFunctor hX W).obj M) d.φ hd
        (chartSectionValue hX hY M aug s hq y) := by
  have h : d.φ ≫ s.1 = s'.1 := by rw [hq, hq', hd]
  unfold chartSectionValue
  rw [chartTransport_restrict hX hY aug d s s' hs h M y]
  exact chartWrap_pull _ _ hq h hq' hd _

/-- The value, at a postcomposed section pair, of a section pulled back from the smaller
chart. -/
theorem chartSectionValue_post {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (k : V ⟶ W) (s : (sectionPairPresheaf aug V hX hY).obj (op c))
    (s' : (sectionPairPresheaf aug W hX hY).obj (op c))
    (hs : s' = ((sectionPairFunctor aug hX hY).map k).hom.app (op c) s)
    {r : c.V ⟶ V.V} (hr : s.1 = r) {q' : c.V ⟶ W.V} (hq' : s'.1 = q') (hd : r ≫ k.φ = q')
    (x : ↥(M.val.obj (op V))) :
    chartSectionValue hX hY M aug s' hq' (etaleSectionPullbackPub aug hX hY M V c s x) =
      spCompApp ((restrictChartFunctor hX W).obj M) r hd (chartPostSection hX M k x) := by
  subst hr
  have h : s.1 ≫ k.φ = s'.1 := by rw [hq', hd]
  unfold chartSectionValue chartPostSection
  rw [chartTransport_post hX hY aug k s s' hs h M x]
  exact chartWrap_pull _ _ rfl h hq' hd _

end HodgeAtoms.Stack
