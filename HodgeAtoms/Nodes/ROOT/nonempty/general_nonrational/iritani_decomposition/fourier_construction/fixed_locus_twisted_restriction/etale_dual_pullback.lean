module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
public import HodgeAtoms.Nodes.def.stack_finite_locally_free_module
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_etale_frames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.finite_locally_free_dual_tensor_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_pullback_chart_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
import TauCeti.CategoryTheory.Monoidal.Rigid.OfClosed
import StacksFrontier.CategoryTheory.Sites.Modules.Colimits

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

/-- The Deligne-Mumford module pullback along a morphism of Deligne-Mumford stacks
commutes with the internal dual of the small etale realization of a Cartesian
finite locally free module, read over the commutative structure ring of the
target stack via the structure sheaf comparison. -/
theorem bigJFixed_etale_dual_pullback {X Z : StackInGroupoids.{0}}
    (w : StackInGroupoids.Hom X Z) (hZ : IsDeligneMumford Z) (hX : IsDeligneMumford X)
    (C : StackFiniteLocallyFreeModule Z) :
    let M := (SheafOfModules.restrictScalars (structureSheafComparison Z).hom).obj
      (stackFiniteLocallyFree_toEtale C)
    Nonempty ((dmModulePullback w hZ hX).obj M.dual ≅
      ((dmModulePullback w hZ hX).obj M).dual) := by
  classical
  haveI := HodgeAtoms.Stack.etaleSite_hasPullbacks Z.toSchPseudofunctor
  haveI := HodgeAtoms.Stack.etaleSite_hasPullbacks X.toSchPseudofunctor
  haveI : ∀ W : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor,
      HasSheafify ((etaleTopology Z.toSchPseudofunctor).over W) AddCommGrpCat.{1} :=
    fun W => by infer_instance
  haveI : ∀ W : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor,
      ((etaleTopology Z.toSchPseudofunctor).over W).WEqualsLocallyBijective
        AddCommGrpCat.{1} := fun W => by infer_instance
  haveI : ∀ (W : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor) (V : Over W),
      HasSheafify (((etaleTopology Z.toSchPseudofunctor).over W).over V)
        AddCommGrpCat.{1} :=
    fun W V => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  haveI : ∀ (W : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor) (V : Over W),
      (((etaleTopology Z.toSchPseudofunctor).over W).over V).WEqualsLocallyBijective
        AddCommGrpCat.{1} := fun W V => by infer_instance
  haveI : ∀ W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      HasSheafify ((etaleTopology X.toSchPseudofunctor).over W) AddCommGrpCat.{1} :=
    fun W => by infer_instance
  haveI : ∀ W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      ((etaleTopology X.toSchPseudofunctor).over W).WEqualsLocallyBijective
        AddCommGrpCat.{1} := fun W => by infer_instance
  haveI : ∀ (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (V : Over W),
      HasSheafify (((etaleTopology X.toSchPseudofunctor).over W).over V)
        AddCommGrpCat.{1} :=
    fun W V => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  haveI : ∀ (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (V : Over W),
      (((etaleTopology X.toSchPseudofunctor).over W).over V).WEqualsLocallyBijective
        AddCommGrpCat.{1} := fun W V => by infer_instance
  -- The etale realization of `C`, read over the commutative structure ring, is
  -- finite locally free (the `hJA` step of `weight_dual`).
  obtain ⟨qC, hqC1, hqC2⟩ :=
    HodgeAtoms.Stack.stackFiniteLocallyFree_toEtale_finiteLocalFrames hZ C
  haveI : qC.IsLocallyFreeData := hqC1
  haveI : qC.IsFiniteType := hqC2
  have hCet : SheafOfModules.isFiniteLocallyFree (structureSheaf Z.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale C) :=
    ⟨qC.isLocallyFree, qC.isFinitePresentation⟩
  have hJZ : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor))
      ((SheafOfModules.restrictScalars (structureSheafComparison Z).hom).obj
        (stackFiniteLocallyFree_toEtale C)) :=
    HodgeAtoms.Stack.restrictScalarsIso_isFiniteLocallyFree (structureSheafComparison Z) _ hCet
  haveI : ((SheafOfModules.restrictScalars (structureSheafComparison Z).hom).obj
      (stackFiniteLocallyFree_toEtale C)).IsLocallyFree := hJZ.1
  haveI : ((SheafOfModules.restrictScalars (structureSheafComparison Z).hom).obj
      (stackFiniteLocallyFree_toEtale C)).IsFinitePresentation := hJZ.2
  have hIsoDT : IsIso (TauCeti.dualTensorIhom
      ((SheafOfModules.restrictScalars (structureSheafComparison Z).hom).obj
        (stackFiniteLocallyFree_toEtale C))) :=
    HodgeAtoms.isIso_dualTensorIhom_of_isFiniteLocallyFree
      (R := structureSheafCommRing Z.toSchPseudofunctor) _ hJZ
  haveI := hIsoDT
  haveI : ExactPairing
      (((SheafOfModules.restrictScalars (structureSheafComparison Z).hom).obj
        (stackFiniteLocallyFree_toEtale C)).dual)
      ((SheafOfModules.restrictScalars (structureSheafComparison Z).hom).obj
        (stackFiniteLocallyFree_toEtale C)) :=
    TauCeti.exactPairingOfIsIsoDualTensorIhom
  -- The ringed-topos module pullback behind `dmModulePullback` is strong monoidal,
  -- so it preserves the internal dual of this finite locally free module.
  haveI : (Sheaf.modulePullback
      (structureSheafCommRing Z.toSchPseudofunctor)
      (structureSheafCommRing X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism w hZ hX)).Monoidal :=
    Sheaf.modulePullbackMonoidal.{1} _ _ _
  haveI : IsIso (monoidalInternalDualComparison
      (Sheaf.modulePullback
        (structureSheafCommRing Z.toSchPseudofunctor)
        (structureSheafCommRing X.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism w hZ hX))
      ((SheafOfModules.restrictScalars (structureSheafComparison Z).hom).obj
        (stackFiniteLocallyFree_toEtale C))) :=
    monoidalInternalDualComparison_isIso _ _
      (((SheafOfModules.restrictScalars (structureSheafComparison Z).hom).obj
        (stackFiniteLocallyFree_toEtale C)).dual)
  show Nonempty ((dmModulePullback w hZ hX).obj
        (((SheafOfModules.restrictScalars (structureSheafComparison Z).hom).obj
          (stackFiniteLocallyFree_toEtale C)).dual) ≅
      ((dmModulePullback w hZ hX).obj
        ((SheafOfModules.restrictScalars (structureSheafComparison Z).hom).obj
          (stackFiniteLocallyFree_toEtale C))).dual)
  rw [dmModulePullback_def]
  exact ⟨asIso (monoidalInternalDualComparison
    (Sheaf.modulePullback
      (structureSheafCommRing Z.toSchPseudofunctor)
      (structureSheafCommRing X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism w hZ hX))
    ((SheafOfModules.restrictScalars (structureSheafComparison Z).hom).obj
      (stackFiniteLocallyFree_toEtale C)))⟩

end HodgeAtoms
