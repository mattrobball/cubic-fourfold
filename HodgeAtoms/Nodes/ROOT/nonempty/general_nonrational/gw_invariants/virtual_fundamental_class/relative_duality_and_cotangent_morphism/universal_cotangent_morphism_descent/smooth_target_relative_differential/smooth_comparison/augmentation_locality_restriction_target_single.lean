module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import TauCeti.Algebra.Homology.Embedding.CochainComplex
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.representable_flat_induces_ringed_topos_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.scheme_stack_map_representable_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models.singlePullbackComparison_homology_isIso

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry HodgeAtoms TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex
open scoped Pseudofunctor.StrongTrans

universe u

local notation "EtaleRing" X:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

variable {Y B : Scheme.{u}} (p : Y ⟶ B)
variable (hY : IsDeligneMumford (schemeStack Y)) (hB : IsDeligneMumford (schemeStack B))
variable [HasDerivedCategory.{u + 1}
  (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack Y))))]

local notation "φ" => inducedEtaleRingedToposMorphism
  (HodgeAtoms.schemeStackMap p : StackInGroupoids.Hom (schemeStack Y) (schemeStack B)) hB hY

set_option linter.style.haveILetI false in
/-- The comparison between the total derived pullback along the open
restriction `V → Y` and the ordinary module pullback, on the degree-zero
relative differential sheaf of `p`, is an isomorphism. -/
@[blueprint "smooth_etale_cotangent_augmentation_locality_restriction_target_single"]
theorem smoothEtaleCotangentAugmentation_restrictionTargetSingleIso
    (V : Y.Opens)
    (hVdm : IsDeligneMumford (schemeStack V.toScheme))
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack V.toScheme))))] :
    IsIso (ringedToposSinglePullbackComparison
      (inducedEtaleRingedToposMorphism
        (HodgeAtoms.schemeStackMap V.ι :
          StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack Y)) hY hVdm) 0
      (Sigma.fst (sheafDifferentialPair.{u + 1}
        (Sheaf.RingedToposMorphism.structureMap φ)))) := by
  classical
  set η := inducedEtaleRingedToposMorphism
    (HodgeAtoms.schemeStackMap V.ι :
      StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack Y)) hY hVdm with hηdef
  set M := Sigma.fst (sheafDifferentialPair.{u + 1}
    (Sheaf.RingedToposMorphism.structureMap φ)) with hMdef
  have hflatV : Flat V.ι := inferInstance
  have hRep := HodgeAtoms.Stack.schemeStackMap_representableFlat V.ι
  have hFlat := HodgeAtoms.Stack.representableFlat_induces_ringedToposFlat
    (HodgeAtoms.schemeStackMap V.ι) hY hVdm hRep
  let α := (sheafCompose _ (forget₂ CommRingCat RingCat.{u + 1})).map η.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1} _).inv.app
      (ringCatSheaf (structureSheafCommRing (schemeStack V.toScheme).toSchPseudofunctor))
  haveI : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 _) α.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 _) α.hom)
  haveI : (SheafOfModules.pushforward.{u + 1} (F := 𝟭 _) (J := _) (K := _) α).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{u + 1}
      (F := 𝟭 _) (J := _) (K := _) α).isRightAdjoint
  have hExact := (Sheaf.modulePullback_preserves_flat _ _ η).2 hFlat
  let F : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) ⥤
    SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack V.toScheme).toSchPseudofunctor)) :=
    Sheaf.modulePullback (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)
      (structureSheafCommRing (schemeStack V.toScheme).toSchPseudofunctor) η
  haveI : Limits.PreservesFiniteLimits F := hExact.1
  haveI : Limits.PreservesFiniteColimits F := hExact.2
  haveI : F.Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso
      (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)
      (structureSheafCommRing (schemeStack V.toScheme).toSchPseudofunctor) η).choose
  rw [DerivedCategory.isIso_iff]
  intro i
  by_cases hi : i = 0
  · subst hi
    exact HodgeAtoms.Stack.singlePullbackComparison_homology_isIso η 0 M
  · have hzCochainA : Limits.IsZero (((CochainComplex.singleFunctor _ 0).obj M).homology i) :=
      CochainComplex.isZero_homology_of_notMem_Icc _ 0 0 (by
        intro h; exact hi (le_antisymm (Finset.mem_Icc.mp h).2 (Finset.mem_Icc.mp h).1))
    have hzCochainB : Limits.IsZero (((CochainComplex.singleFunctor _ 0).obj
        (F.obj M)).homology i) :=
      CochainComplex.isZero_homology_of_notMem_Icc _ 0 0 (by
        intro h; exact hi (le_antisymm (Finset.mem_Icc.mp h).2 (Finset.mem_Icc.mp h).1))
    have hzTgt : Limits.IsZero ((DerivedCategory.homologyFunctor _ i).obj
        ((DerivedCategory.singleFunctor _ 0).obj (F.obj M))) :=
      hzCochainB.of_iso (((DerivedCategory.homologyFunctor _ i).mapIso
          ((DerivedCategory.singleFunctorIsoCompQ _ 0).app _)) ≪≫
        (DerivedCategory.homologyFunctorFactors _ i).app _)
    obtain ⟨e, -⟩ := (Sheaf.ringedToposTotalLeftPullback_structures
      (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)
      (structureSheafCommRing (schemeStack V.toScheme).toSchPseudofunctor)
      η).2.2.choose_spec
      ((CochainComplex.singleFunctor _ 0).obj M) i
    have hzSrc : Limits.IsZero ((DerivedCategory.homologyFunctor _ i).obj
        ((Sheaf.ringedToposTotalLeftPullback
          (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)
          (structureSheafCommRing (schemeStack V.toScheme).toSchPseudofunctor) η).obj
          ((DerivedCategory.singleFunctor _ 0).obj M))) :=
      (F.map_isZero hzCochainA).of_iso
        (((DerivedCategory.homologyFunctor _ i).mapIso
          ((Sheaf.ringedToposTotalLeftPullback
            (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)
            (structureSheafCommRing (schemeStack V.toScheme).toSchPseudofunctor) η).mapIso
            ((DerivedCategory.singleFunctorIsoCompQ _ 0).app M))) ≪≫ e)
    exact hzSrc.isIso hzTgt _

end HodgeAtoms.Stack
