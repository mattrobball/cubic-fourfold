module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.normalChartEtaleModule
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_etale_frames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_pullback_chart_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.etale_zariski_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.psi_line_scheme_comparison.scheme_realization_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import StacksFrontier.CategoryTheory.Sites.Modules.Colimits

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

/-- The identity fibre of a Cartesian finite locally free module on the stack of a
scheme is isomorphic, through its normal chart realization, to the small étale
realization of the module transported to the commutative-ring structure sheaf. -/
theorem bigJFixed_bundle_native (D : Scheme.{0})
    (C : StackFiniteLocallyFreeModule (schemeStack D)) :
    Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison (schemeStack D)).hom).obj
        (stackFiniteLocallyFree_toEtale C) ≅
      (normalChartEtaleModule D).obj (C.pullback ⟨D, ⟨⟨𝟙 D⟩⟩⟩).obj) := by
  classical
  haveI := HodgeAtoms.Stack.etaleSite_hasPullbacks (schemeStack D).toSchPseudofunctor
  haveI : ∀ X : AlgebraicSpaceEtaleObject (schemeStack D).toSchPseudofunctor,
      HasSheafify ((etaleTopology (schemeStack D).toSchPseudofunctor).over X) AddCommGrpCat.{1} :=
    fun X => by infer_instance
  haveI : ∀ X : AlgebraicSpaceEtaleObject (schemeStack D).toSchPseudofunctor,
      ((etaleTopology (schemeStack D).toSchPseudofunctor).over X).WEqualsLocallyBijective
        AddCommGrpCat.{1} := fun X => by infer_instance
  haveI : ∀ (X : AlgebraicSpaceEtaleObject (schemeStack D).toSchPseudofunctor) (W : Over X),
      HasSheafify (((etaleTopology (schemeStack D).toSchPseudofunctor).over X).over W)
        AddCommGrpCat.{1} :=
    fun X W => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  haveI : ∀ (X : AlgebraicSpaceEtaleObject (schemeStack D).toSchPseudofunctor) (W : Over X),
      (((etaleTopology (schemeStack D).toSchPseudofunctor).over X).over W).WEqualsLocallyBijective
        AddCommGrpCat.{1} := fun X W => by infer_instance
  -- Step 1: the transported étale realization is finite locally free (as `hJA` in `weight_dual`).
  obtain ⟨qC, hqC1, hqC2⟩ :=
    HodgeAtoms.Stack.stackFiniteLocallyFree_toEtale_finiteLocalFrames
      (schemeStack_isDeligneMumford D) C
  haveI : qC.IsLocallyFreeData := hqC1
  haveI : qC.IsFiniteType := hqC2
  have hCet : SheafOfModules.isFiniteLocallyFree
      (structureSheaf (schemeStack D).toSchPseudofunctor) (stackFiniteLocallyFree_toEtale C) :=
    ⟨qC.isLocallyFree, qC.isFinitePresentation⟩
  have hJA : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack D).toSchPseudofunctor))
      ((SheafOfModules.restrictScalars (structureSheafComparison (schemeStack D)).hom).obj
        (stackFiniteLocallyFree_toEtale C)) :=
    HodgeAtoms.Stack.restrictScalarsIso_isFiniteLocallyFree
      (structureSheafComparison (schemeStack D)) _ hCet
  -- Step 2: descend the transported realization to a finite locally free module on `D`.
  obtain ⟨N, hN, ⟨e⟩⟩ :=
    HodgeAtoms.Stack.exists_normalChartEtaleModule_iso_of_isFiniteLocallyFree D _ hJA
  -- Step 3: identify the identity fibre with `N` and compose.
  obtain ⟨u⟩ := HodgeAtoms.Stack.stackFiniteLocallyFree_pullback_id_iso_of_normalChartEtaleModule
    D (schemeStack_isDeligneMumford D) C N hN e.symm
  exact ⟨e.symm ≪≫ (normalChartEtaleModule D).mapIso u.symm⟩

end HodgeAtoms
