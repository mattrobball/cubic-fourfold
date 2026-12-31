module
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.def.qrr_twisted_evaluation_cycle.stable_map_universal_curve_public.proj
public import HodgeAtoms.Nodes.def.qrr_twisted_evaluation_cycle.stable_map_universal_curve_public.curve
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.index_two
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_push_pull.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.api.universalCurvePushforwardResolution_fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex
public section
namespace HodgeAtoms.Stack
open scoped CategoryTheory.MonoidalCategory
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
set_option quotPrecheck false
local notation "FLF[" M "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor _))) M
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)
local notation "Two[" K ", " E₁ ", " E₀ "]" =>
  ((K).IsStrictlyGE (-1) ∧ (K).IsStrictlyLE 0 ∧ FLF[(K).X (-1)] ∧ FLF[(K).X 0] ∧
    Nonempty (EtaleOf E₁ ≅ ((K).X (-1)).dual) ∧ Nonempty (EtaleOf E₀ ≅ ((K).X 0).dual))
local notation "Ret[" M "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor M)
open AlgebraicTopology.Singular
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

/-- The chosen index resolution on the central universal curve presents
the dual derived direct image with its two given bundles. -/
theorem bigJFixed_centre_two
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (U : StableMapUniversalCurve Y n β)
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X)
    (V : DifferentialStackModules (schemeStack Y.scheme)) (hV : FLF[V])
    (R : StableMapIndexResolution U hM V) :
    let f := inducedEtaleRingedToposMorphism U.f (schemeStack_isDeligneMumford Y.scheme) U.isDeligneMumford
    let π := inducedEtaleRingedToposMorphism U.proj hM U.isDeligneMumford
    let A := (Sheaf.modulePullback (Ret[schemeStack Y.scheme]) (Ret[U.curve]) f).obj V
    let K := (unboundedTotalDirectImage π).obj
      ((DerivedCategory.singleFunctor (DifferentialStackModules U.curve) 0).obj A)
    let P := (dmStackDerivedPullback U.f (schemeStack_isDeligneMumford Y.scheme) U.isDeligneMumford).obj
      ((DerivedCategory.singleFunctor (DifferentialStackModules (schemeStack Y.scheme)) 0).obj V)
    Nonempty ((unboundedTotalDirectImage π).obj P ≅ K) ∧
    ∃ G : CochainComplex (DifferentialStackModules (stableMapDMRealization Y n β).X) ℤ,
      Two[G,R.EB,R.EA] ∧ Nonempty (DerivedCategory.Q.obj G ≅ complexDual K) := by
  intro f π A K P
  constructor
  · have := singlePullbackIsIsoOfFiniteLocallyFree _ _ f V hV
    refine ⟨(unboundedTotalDirectImage π).mapIso ?_⟩
    dsimp only [P]
    rw [dmStackDerivedPullback_eq]
    exact asIso (ringedToposSinglePullbackComparison f 0 V)
  have hTT := twoTermIndexComplex
    (C := ⟨U.curve, U.proj.vcomp (stableMapDMRealization Y n β).toBase⟩)
    (M := stableMapDMRealization Y n β) (Y := CategoryTheory.Over.mk Y.structureMap)
    (StackOver.Hom.mk' U.proj (fun T x => rfl)) U.f U.isDeligneMumford hM U.isProper U.isFlat
    (universalCurvePushforwardResolution_fibre Y n β U)
    (ShortComplex.mk R.a R.b R.w) R.shortExact hV R.finiteLocallyFree_A R.finiteLocallyFree_B
    R.generated_A.choose R.generated_A.choose_spec R.generated_B.choose R.generated_B.choose_spec
  obtain ⟨hPE, -, -, -, -, -, iV, -⟩ := hTT
  have hA := (hPE R.A (Set.mem_insert _ _)).1
  have hB := (hPE R.B (Set.mem_insert_of_mem _ (Set.mem_singleton _))).1
  obtain ⟨a⟩ := R.represents_A
  obtain ⟨b⟩ := R.represents_B
  rw [U.pushPull_def hM] at a b
  exact bigJFixed_index_two _ _ hA hB R.EA R.EB a b K iV

end HodgeAtoms.Stack
