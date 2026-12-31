module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order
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

/-- Refine a pointed chart into a trivializing cover, keeping the component through
the lifted point. Normality makes that component integral. -/
@[blueprint "HodgeAtoms.Stack.exists_framedOrderChart"]
theorem exists_framedOrderChart
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W) (D : IntegralClosedSubstack a.source)
    {R : Sheaf (etaleTopology a.source.X.toSchPseudofunctor) RingCat.{u + 1}}
    (M : SheafOfModules.{u + 1} R) [TauCeti.SheafOfModules.IsInvertible (R := R) M] :
    ∃ c : sectionOrderChartEtale Y W a D,
      let A : AlgebraicSpaceEtaleObject a.source.X.toSchPseudofunctor :=
        ⟨AlgSpace.ofScheme.obj c.U, c.p, c.hp⟩
      Nonempty (_root_.SheafOfModules.unit (R.over A) ≅ M.over A) := by
  classical
  obtain ⟨c⟩ := sectionOrderChartEtale_exists Y W a D
  let X := a.source.X
  let A : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj c.U, c.p, c.hp⟩
  let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M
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
  exact ⟨c', ⟨(TauCeti.SheafOfModules.freePUnitIsoUnit (R.over Q)).symm ≪≫
    t.isoOver i (j ≫ l ≫ h)⟩⟩

/-- Restricting along a ring isomorphism preserves the basis section of a slice frame. -/
@[blueprint "HodgeAtoms.Stack.restrictFrame_one"]
theorem restrictFrame_one
    {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {R S : Sheaf J RingCat.{u}} (f : R ⟶ S) [IsIso f]
    (F : SheafOfModules.{u} S) (A : C)
    (e : _root_.SheafOfModules.unit (S.over A) ≅ F.over A) :
    ∃ d : _root_.SheafOfModules.unit (R.over A) ≅
        ((SheafOfModules.restrictScalars.{u} f).obj F).over A,
      ∀ V : (Over A)ᵒᵖ, d.hom.val.app V (1 : (R.over A).obj.obj V) =
        e.hom.val.app V (1 : (S.over A).obj.obj V) := by
  let g : R.over A ⟶ S.over A := (J.overPullback RingCat.{u} A).map f
  have : IsIso g := inferInstanceAs (IsIso ((J.overPullback RingCat.{u} A).map f))
  let j := Stacks.SheafOfModules.ChangeOfRings.unitToRestrictScalarsUnit g
  refine ⟨asIso j ≪≫ (SheafOfModules.restrictScalars.{u} g).mapIso e, ?_⟩
  intro V
  exact congrArg (fun x : (S.over A).obj.obj V => e.hom.val.app V x)
    (Stacks.SheafOfModules.ChangeOfRings.unitToRestrictScalarsUnit_val_app_one g V)

/-- In a slice frame the transported tensor power takes a section of coordinate r
to a section of coordinate r raised to the tensor exponent. -/
private theorem exists_powerFrame
    (X : StackInGroupoids.{u})
    (M : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
    (A : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (e : _root_.SheafOfModules.unit ((structureSheaf X.toSchPseudofunctor).over A) ≅ M.over A)
    (n : ℕ) :
    let R := structureSheaf X.toSchPseudofunctor
    let P := TauCeti.SheafOfModules.nFoldSheafTensorPower
      (structureSheafCommRing X.toSchPseudofunctor)
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).hom).obj M) (n + 1)
    let T := (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).inv).obj P.1
    ∃ d : _root_.SheafOfModules.unit (R.over A) ≅ T.over A,
      ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (i : V ⟶ A)
        (r : R.obj.obj (op V)),
        r ^ (n + 1) • (show T.val.obj (op V) from
          d.hom.val.app (op (Over.mk i)) (1 : R.obj.obj (op V))) =
        P.2 (op V) (fun _ => r • (show M.val.obj (op V) from
          e.hom.val.app (op (Over.mk i)) (1 : R.obj.obj (op V)))) := by
  intro R P T
  let Rc := structureSheafCommRing X.toSchPseudofunctor
  let S := TauCeti.SheafOfModules.ringCatSheaf Rc
  let f : S ≅ R := structureSheafComparison X
  let F := (SheafOfModules.restrictScalars.{u + 1} f.hom).obj M
  obtain ⟨ec, hec⟩ := restrictFrame_one f.hom M A e
  obtain ⟨ep, hep⟩ := nFoldSheafTensorPower_frame_over_of_unitIso Rc F A ec n
  obtain ⟨d, hd⟩ := restrictFrame_one f.inv P.1 A ep
  refine ⟨d, ?_⟩
  intro V i r
  let B := op (Over.mk i)
  let b : M.val.obj (op V) := e.hom.val.app B (1 : R.obj.obj (op V))
  let bc : F.val.obj (op V) := ec.hom.val.app B (1 : S.obj.obj (op V))
  let bp : P.1.val.obj (op V) := d.hom.val.app B (1 : R.obj.obj (op V))
  let c : S.obj.obj (op V) := f.inv.hom.app (op V) r
  have hc : f.hom.hom.app (op V) c = r :=
    congr($(f.inv_hom_id).hom.app (op V) r)
  have hb : (show M.val.obj (op V) from bc) = b := hec B
  have hbc : (show M.val.obj (op V) from c • bc) = r • b := by
    exact congrArg₂ (fun (x : R.obj.obj (op V)) (y : M.val.obj (op V)) => x • y) hc hb
  have hbp : bp = P.2 (op V) (fun _ => bc) := (hd B).trans (hep B)
  have hpow : f.inv.hom.app (op V) (r ^ (n + 1)) = c ^ (n + 1) := map_pow _ _ _
  calc
    _ = c ^ (n + 1) • bp :=
      congrArg (fun x : S.obj.obj (op V) => x • bp) hpow
    _ = c ^ (n + 1) • P.2 (op V) (fun _ => bc) :=
      congrArg (fun y : P.1.val.obj (op V) => c ^ (n + 1) • y) hbp
    _ = P.2 (op V) (fun _ => c • bc) :=
      (nFoldSheafTensorPower_pureTensor_smul Rc F (n + 1) c (fun _ => bc)).symm
    _ = _ := congrArg (P.2 (op V)) (funext fun _ => hbc)

/-- Read a section divisor in a global frame using the coordinate on its dense open. -/
theorem divisor_in_global_frame {U : Scheme.{u}} [IsIntegral U] [IsLocallyNoetherian U]
    (N : U.Modules) [SheafOfModules.isInvertible U N] {O : U.Opens} [Nonempty O]
    (e : _root_.SheafOfModules.free (R := U.ringCatSheaf.over O) PUnit ≅ N.over O)
    (hO : Dense (O : Set U))
    (t : _root_.SheafOfModules.free (R := U.ringCatSheaf.over ⊤) PUnit ≅ N.over ⊤)
    (r : Γ(U, O))
    (h : trivializationGenerator N e =
      r • N.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (trivializationGenerator N t))
    (x : U) :
    HodgeAtoms.Chow.rationalSectionDivisor N e hO x = U.ord (U.germToFunctionField O r) x := by
  let : Nonempty (⊤ : U.Opens) := ⟨⟨x, trivial⟩⟩
  have hr := congrArg (rationalFunction N e hO O) h
  rw [rationalFunction_smul, rationalFunction_map, ← coe_trivializationGeneratorRationalUnit,
    ← coe_trivializationGeneratorRationalUnit, HodgeAtoms.Chow.trivializationGeneratorRationalUnit_self] at hr
  have hi : U.germToFunctionField O r = ↑((trivializationGeneratorRationalUnit N e hO t)⁻¹) :=
    Units.eq_inv_of_mul_eq_one_right hr.symm
  rw [HodgeAtoms.Chow.rationalSectionDivisor_apply N e hO t (show x ∈ (⊤ : U.Opens) from trivial), hi]

/-- The order of a pure tensor power rational section along an integral closed substack of
the normalization source is the exponent times the order of the original section. -/
@[blueprint "section_order_tensor_power"]
theorem sectionOrder_tensorPowerRationalSection
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W)
    (M : SheafOfModules.{u + 1} (structureSheaf a.source.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf
      a.source.X.toSchPseudofunctor) M]
    (s : rationalSection a.source.X M)
    (hs : s ≠ zeroRationalSection a.source.X M)
    (k : ℕ) (hk : 1 ≤ k)
    [TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf a.source.X.toSchPseudofunctor)
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison a.source.X).inv).obj
        (TauCeti.SheafOfModules.nFoldSheafTensorPower
          (structureSheafCommRing a.source.X.toSchPseudofunctor)
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison a.source.X).hom).obj M) k).1)]
    (ht : tensorPowerRationalSection M k s ≠
      zeroRationalSection a.source.X _)
    (D : IntegralClosedSubstack a.source) :
    sectionOrder Y W a _ (tensorPowerRationalSection M k s)
        ht D =
      (k : ℤ) * sectionOrder Y W a M s hs D := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  let X := a.source.X
  let hX : IsDeligneMumford X := a.sourceWhole.isDeligneMumford
  let R := structureSheaf X.toSchPseudofunctor
  let P := TauCeti.SheafOfModules.nFoldSheafTensorPower
    (structureSheafCommRing X.toSchPseudofunctor)
    ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).hom).obj M) (n + 1)
  let T : SheafOfModules.{u + 1} R :=
    (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).inv).obj P.1
  let t : rationalSection X T := tensorPowerRationalSection M (n + 1) s
  obtain ⟨c, ⟨e⟩⟩ := exists_framedOrderChart Y W a D M
  let : IsIntegral c.U := c.hIntegral
  let : IsLocallyNoetherian c.U := c.hLocallyNoetherian
  let A : AlgebraicSpaceEtaleObject X.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj c.U, c.p, c.hp⟩
  obtain ⟨d, hd⟩ := exists_powerFrame X M A e n
  obtain ⟨j, ρ, hframe⟩ := exists_chartFrameComparison X hX c.U c.p c.hp
  -- Read s in the frame of M on the whole chart.
  obtain ⟨m⟩ := sectionOrderChartTrivialization_exists Y W a M s hs D c
  let : SheafOfModules.isInvertible c.U m.Mchart := m.hInvertible
  let : Nonempty m.O := m.hDense.nonempty.to_subtype
  obtain ⟨b, hb⟩ := hframe M m.Mchart m.hMchart e
  let i : m.O ⟶ (⊤ : c.U.Opens) := homOfLE le_top
  obtain ⟨r, hr, -⟩ := existsUnique_map_trivializationGenerator_eq_smul m.Mchart m.e b (𝟙 m.O) i
  rw [op_id, m.Mchart.presheaf.map_id, ConcreteCategory.id_apply] at hr
  let v : Γ(c.U, m.O) := r.val
  let V := zariskiRestrictionObj X.toSchPseudofunctor c.U c.p c.hp m.O
  let y : M.val.obj (op V) := m.sRep.sectionData.val (op ⟨V, m.hChartMem⟩)
  have hy : y = ρ m.O v • (show M.val.obj (op V) from
      e.hom.val.app (op (Over.mk (j m.O))) (1 : R.obj.obj (op V))) := by
    exact m.hGenerator.symm.trans ((congrArg (fun z : Γ(m.Mchart, m.O) =>
      m.hMchart.hom.app (op m.O) (ULift.up z)) hr).trans (hb m.O v))
  -- Use the same dense open for the tensor power. Its coordinate is a unit there.
  obtain ⟨N, α, hN, -⟩ := sectionOrderChartTrivializationModule_exists Y W a T D c
  let : SheafOfModules.isInvertible c.U N := hN
  obtain ⟨bt, hbt⟩ := hframe T N α d
  let z : Γ(N, m.O) := v ^ (n + 1) • N.presheaf.map i.op (trivializationGenerator N bt)
  have hz : m.O ≤ N.nonvanishingLocus z := by
    have hu : IsUnit (v ^ (n + 1)) := r.isUnit.pow _
    dsimp only [z]
    rw [nonvanishingLocus_smul, c.U.basicOpen_of_isUnit hu, nonvanishingLocus_map,
      nonvanishingLocus_trivializationGenerator, inf_top_eq, inf_idem]
  obtain ⟨et, het⟩ := HodgeAtoms.exists_trivialization_generator_eq N z hz
  let rt := tensorPowerRepresentative M (n + 1) m.sRep
  have hrt : rationalSection.mk rt = t :=
    (tensorPowerRationalSection_mk M (n + 1) m.sRep).symm.trans
      (congrArg (tensorPowerRationalSection M (n + 1)) m.sRep_eq)
  have hm : ∀ (S : Scheme.{u}) (g : AlgSpace.ofScheme.obj S ⟶ V.V) (x : S),
      dmFiniteTypeProperStacks.pointOfScheme X S
        (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom g.hom) V.v) x ∈ rt.denseOpen.val := by
    dsimp only [rt]
    rw [tensorPowerRepresentative_denseOpen]
    exact m.hChartMem
  have hgen : α.hom.app (op m.O) (ULift.up (trivializationGenerator N et)) =
      rt.sectionData.val (op ⟨V, hm⟩) := by
    have heval := tensorPowerRepresentative_sectionData_val_apply M (n + 1) m.sRep V m.hChartMem hm
    have hscale := hbt m.O (v ^ (n + 1))
    rw [map_pow] at hscale
    have hy' := congrArg (P.2 (op V)) (funext fun _ : Fin (n + 1) => hy)
    exact (congrArg (fun w : Γ(N, m.O) => α.hom.app (op m.O) (ULift.up w)) het).trans
      (hscale.trans ((hd V (j m.O) (ρ m.O v)).trans (hy'.symm.trans heval.symm)))
  let mt : sectionOrderChartTrivialization Y W a T t ht D c :=
    { Mchart := N, hMchart := α, hInvertible := hN
      O := m.O, e := et, hDense := m.hDense
      sRep := rt, sRep_eq := hrt, hChartMem := hm, hGenerator := hgen }
  obtain ⟨pm⟩ := sectionOrderChartPulled_exists Y W a M s hs D c m
  obtain ⟨pt⟩ := sectionOrderChartPulled_exists Y W a T t ht D c mt
  have hsOrder : sectionOrder Y W a M s hs D =
      HodgeAtoms.Chow.rationalSectionDivisor m.Mchart m.e m.hDense c.u :=
    sectionOrderChartData_independent Y W a M s hs D _ ⟨c, m, pm⟩
  have htOrder : sectionOrder Y W a T t ht D =
      HodgeAtoms.Chow.rationalSectionDivisor N et m.hDense c.u :=
    sectionOrderChartData_independent Y W a T t ht D _ ⟨c, mt, pt⟩
  refine htOrder.trans ?_
  rw [hsOrder, divisor_in_global_frame m.Mchart m.e m.hDense b v hr,
    divisor_in_global_frame N et m.hDense bt (v ^ (n + 1)) het, map_pow, Scheme.ord_pow]

end HodgeAtoms.Stack
