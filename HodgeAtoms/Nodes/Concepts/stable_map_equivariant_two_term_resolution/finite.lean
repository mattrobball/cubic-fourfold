module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.etaleSchemeChartPullbackSliceIsoGeneral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.chart_slice_inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_amplitude
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteType
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.Constructions.BinaryProducts
import Oka.Algebra.Category.ModuleCat.Sheaf.Generators

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks
set_option backward.isDefEq.respectTransparency false

/-- On a chart carrying a two-term model, zeroth homology is a quotient of a bundle. -/
private theorem finiteTypeHomologyZeroOnChart {X : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) {K : DerivedCategory (DifferentialStackModules X)}
    (C : CochainComplex (DifferentialStackModules X) ℤ)
    (m : DerivedCategory.Q.obj C ≅ K)
    {V : Scheme.{0}} (v : StackInGroupoids.Hom (schemeStack V) X)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (hp : HasLocalPresentation hX K v) :
    ((C.homology 0).over ⟨AlgSpace.ofScheme.obj V, v, hv⟩).IsFiniteType := by
  obtain ⟨hV, inst, P, hz, hP, ⟨e⟩⟩ := hp
  let := inst
  have hflat : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) v := by
    refine ⟨hv.1, hv.2.1, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := hv.2.2 T t
    have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨R, π, inferInstance⟩
  obtain ⟨hlim,hcol⟩ := representableFlat_modulePullback_exact v hX hV hflat
  let φ := inducedEtaleRingedToposMorphism v hX hV
  let H := DerivedCategory.homologyFunctor (DifferentialStackModules (schemeStack V)) 0
  let U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj V, v, hv⟩
  let F := normalChartSliceModules hX U
  have : F.IsEquivalence := normalChartSliceModules_isEquivalence_general hX U
  obtain ⟨cmp⟩ := etaleSchemeChartPullbackSliceIsoGeneral hX v hv
  let i : P.homology 0 ≅ F.obj ((C.homology 0).over U) :=
    ((DerivedCategory.homologyFunctorFactors _ 0).app P).symm ≪≫
    H.mapIso (e.symm ≪≫ (dmStackDerivedPullback v hX hV).mapIso m.symm) ≪≫
    ((Sheaf.ringedToposTotalLeftPullback_structures _ _ φ).2.2.choose_spec C 0).choose ≪≫
    cmp.app (C.homology 0)
  have : IsIso (P.iCycles 0) := P.isIso_iCycles 0 1 (ComplexShape.next_eq' _ rfl)
    ((hz 1 (by decide) (by decide)).eq_of_tgt _ _)
  let p := inv (P.iCycles 0) ≫ P.homologyπ 0 ≫ i.hom
  have : Epi p := by dsimp only [p]; infer_instance
  let q := F.asEquivalence.inverse.map p ≫ (F.asEquivalence.unitIso.app _).inv
  have : Epi q := by dsimp only [q]; infer_instance
  have : (F.asEquivalence.inverse.obj (P.X 0)).IsFinitePresentation :=
    (normalChartSliceModules_inverse_isFiniteLocallyFree_early hX U _ (hP 0 (.inr rfl))).2
  have : HasBinaryProducts (Over U) := hasBinaryProducts_of_hasTerminal_and_pullbacks _
  exact SheafOfModules.IsFiniteType.of_epi
    (R := ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over U))
    (M := F.asEquivalence.inverse.obj (P.X 0)) (N := (C.homology 0).over U) q

/-- Zeroth homology of a perfect complex of amplitude in [−1,0] on a DM stack is of finite type. -/
theorem finiteTypeHomologyZero {X : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) {K : DerivedCategory (DifferentialStackModules X)}
    (C : CochainComplex (DifferentialStackModules X) ℤ)
    (m : DerivedCategory.Q.obj C ≅ K) (hK : PerfectAmplitudeComplex X hX K) :
    (C.homology 0).IsFiniteType := by
  obtain ⟨ι, V, v, hv, hcov, hp⟩ := hK
  let U : ι → AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
    fun i => ⟨AlgSpace.ofScheme.obj (V i), v i, hv i⟩
  have : ∀ i, ((C.homology 0).over (U i)).IsFiniteType :=
    fun i => finiteTypeHomologyZeroOnChart hX C m (v i) (hv i) (hp i)
  exact SheafOfModules.IsFiniteType.of_coversTop
    (R := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) (M := C.homology 0) U
    (jointEtaleCharts_coversTop hX V v hv hcov)

end HodgeAtoms
