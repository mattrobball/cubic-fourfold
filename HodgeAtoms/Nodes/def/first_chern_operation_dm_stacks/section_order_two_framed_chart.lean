module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_tensor_power
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.tensor_power_rational_section
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.zero_rational_section
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_independent
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_trivialization
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled
import HodgeAtoms.Nodes.«def».chow.rational_section_divisor
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_etale_chart
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_trivialization_module
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_finite_support_child2_charts
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.tensor_power_rational_section.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.tensor_power_representative.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.nfold_pure_tensor_smul
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.nfold_pure_tensor_frame_over
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.normal_etale_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.unit_trivializationGeneratorRationalUnit_self
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_point_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.affine_section_basis_lifts_across_reduction.affine_section_basis_preserved.child1.child1Child1
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization
import StacksFrontier.AlgebraicGeometry.Properties.NormalConnectedIntegral
import StacksFrontier.CategoryTheory.Sites.Cohomology.Perfect.PerfectnessAlongADenseSubsite
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Restriction
import TauCeti.AlgebraicGeometry.Modules.RationalEmbedding


public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces AlgebraicGeometry.Scheme.Modules
open scoped Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- A pointed order chart admits simultaneous frames for two invertible modules. -/
@[blueprint "section_order_two_framed_chart"]
theorem exists_two_framedOrderChart
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W) (D : IntegralClosedSubstack a.source)
    {R : Sheaf (etaleTopology a.source.X.toSchPseudofunctor) RingCat.{u + 1}}
    (M N : SheafOfModules.{u + 1} R) [TauCeti.SheafOfModules.IsInvertible (R := R) M]
    [TauCeti.SheafOfModules.IsInvertible (R := R) N] :
    ∃ c : sectionOrderChartEtale Y W a D,
      let A : AlgebraicSpaceEtaleObject a.source.X.toSchPseudofunctor :=
        ⟨AlgSpace.ofScheme.obj c.U, c.p, c.hp⟩
      Nonempty (_root_.SheafOfModules.unit (R.over A) ≅ M.over A) ∧
        Nonempty (_root_.SheafOfModules.unit (R.over A) ≅ N.over A) := by
  classical
  obtain ⟨c, ⟨eM⟩⟩ := exists_framedOrderChart Y W a D M
  let X := a.source.X
  let A : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj c.U, c.p, c.hp⟩
  let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N
  obtain ⟨Z, g, ⟨i, ⟨h⟩⟩, z, hz⟩ := etaleTopology_pointSurj_of_mem X
    a.sourceWhole.isDeligneMumford (t.coversTop A) (schemePoint c.U c.u)
  obtain ⟨U, b, hb⟩ := Z.V.property.exists_etaleAtlas
  obtain ⟨x, hx⟩ := etaleAtlas_points_surjective b hb z
  let φ : AlgSpace.ofScheme.obj U ⟶ Z.V := ObjectProperty.homMk b
  let p : StackInGroupoids.Hom (schemeStack U) X := (ofPresheafHom b).vcomp Z.v
  have hp : IsRepresentableWith (HoldsViaSome @Etale) p :=
    compositionRepresentableEtale _ Z.v
      ((isEtaleSpaceHom_iff φ).mp (isEtaleSpaceHom_of_etaleAtlas φ hb)) Z.isEtale
  let P : AlgebraicSpaceEtaleObject X.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj U, p, hp⟩
  let l : P ⟶ Z := ⟨φ, Iso.refl _⟩
  let f := l ≫ g
  let v : U ⟶ c.U := yoneda.preimage (EtaleSiteHom.φ f).hom
  have hv : yoneda.map v = (EtaleSiteHom.φ f).hom := yoneda.map_preimage _
  have hvx : v x = c.u := by
    apply schemePoint_injective c.U
    rw [← schemePoint_map, hv]
    exact (pointsMap_comp b (EtaleSiteHom.φ g).hom (schemePoint U x)).trans
      ((congrArg (Points.map (EtaleSiteHom.φ g).hom) hx).trans hz)
  have hpx : StackPoints.ofScheme p x = StackPoints.ofScheme c.p c.u := by
    rw [← hvx, ← StackPoints.ofScheme_precomp, hv]
    exact StackPoints.ofScheme_eq_of_modification (EtaleSiteHom.iso f).hom.as x
  let fU : U ⟶ B := a.source.str ((p.app (.mk (op U))).toFunctor.obj
    (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))
  let : LocallyOfFiniteType fU :=
    chart_locallyOfFiniteType a.source a.sourceWhole.isFiniteType U p hp
  let : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian fU
  let : IsNormalScheme U := a.normal_etale_chart U p hp
  let C : U.Opens := ⟨connectedComponent x,
    Stacks.Chow.isOpen_connectedComponent_of_isLocallyNoetherian x⟩
  let y : C.toScheme := ⟨x, mem_connectedComponent⟩
  let : IsLocallyNoetherian C.toScheme := isLocallyNoetherian_of_isOpenImmersion C.ι
  let : Stacks.AlgebraicGeometry.IsNormal C.toScheme :=
    (Stacks.AlgebraicGeometry.isNormal_iff_stalk_normal C.toScheme).2
      (fun _ => ⟨inferInstance, inferInstance⟩)
  let : Nonempty C.toScheme := ⟨y⟩
  let : PreconnectedSpace C.toScheme := Subtype.preconnectedSpace isPreconnected_connectedComponent
  let : ConnectedSpace C.toScheme := ⟨inferInstance⟩
  let q : StackInGroupoids.Hom (schemeStack C.toScheme) X :=
    (ofPresheafHom (yoneda.map C.ι)).vcomp p
  have hq : IsRepresentableWith (HoldsViaSome @Etale) q :=
    compositionRepresentableEtale _ p (schemeMap_isRepresentableWith C.ι inferInstance) hp
  obtain ⟨F, hF, hEq⟩ := points_map_continuous q
  obtain ⟨T, d, w, hw, he⟩ := c.hGeneric
  let c' : sectionOrderChartEtale Y W a D :=
    { U := C.toScheme, p := q, hp := hq
      hSchemeDM := schemeStack_isDeligneMumford C.toScheme
      fPts := F, hfPts := hF, hfPtsEq := hEq
      hPullDense := etaleChart_pullDense q hq F hEq
      hIntegral := Stacks.AlgebraicGeometry.isIntegral_of_isNormal_of_connectedSpace C.toScheme
      hLocallyNoetherian := inferInstance
      u := y
      hGeneric := ⟨T, d, w, hw, (StackPoints.ofScheme_precomp p C.ι y).trans (hpx.trans he)⟩ }
  let Q : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj C.toScheme, q, hq⟩
  let j : Q ⟶ P := ⟨AlgSpace.ofScheme.map C.ι, Iso.refl _⟩
  let k : Q ⟶ A := j ≫ f
  let eM' : _root_.SheafOfModules.unit (R.over Q) ≅ M.over Q :=
    (SheafOfModules.overMapUnitIso (R := R) k).symm ≪≫
      (SheafOfModules.overMap R k).mapIso eM ≪≫ (SheafOfModules.overFunctorMap R k).app M
  refine ⟨c', ⟨eM'⟩, ?_⟩
  exact ⟨(TauCeti.SheafOfModules.freePUnitIsoUnit (R.over Q)).symm ≪≫
    t.isoOver i (j ≫ l ≫ h)⟩


end HodgeAtoms.Stack
