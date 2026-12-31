module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.smooth_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.smooth_ge.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmCotangentPresentationIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.module_pullback
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry DerivedCategory
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe u

local notation "EtaleRing" X:max =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

set_option backward.isDefEq.respectTransparency false in
/-- Any derived pullback of this smooth relative object is a vector bundle in degree zero. -/
theorem affineObstruction_smooth_single
    {X Y : StackInGroupoids.{u}} {U : Scheme.{u}}
    {f : StackInGroupoids.Hom X (schemeStack U)}
    (A : RelativeDmCotangentPresentation f) (hX : IsDeligneMumford X)
    (hf : IsRepresentableWith (HoldsViaSome @Smooth) f)
    (g : StackInGroupoids.Hom Y X) (hY : IsDeligneMumford Y)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing Y))] :
    ∃ F : SheafOfModules.{u + 1} (EtaleRing Y),
      SheafOfModules.isFiniteLocallyFree (EtaleRing Y) F ∧
      Nonempty ((dmStackDerivedPullback g hX hY).obj
        (A.cotangentObject hX (schemeStack_isDeligneMumford U).isAlgebraicStack) ≅
          (singleFunctor _ 0).obj F) := by
  let hU := schemeStack_isDeligneMumford U
  let K := A.cotangentObject hX hU.isAlgebraicStack
  have hge : K.IsGE 0 := affineObstruction_smooth_ge A hX hf
  have hl : (dmEtaleCotangentComplex f hX hU).IsLE 0 :=
    ringedToposCotangentComplex_isLE (inducedEtaleRingedToposMorphism f hU hX)
  have hle : K.IsLE 0 :=
    TStructure.t.isLE_of_iso (dmCotangentPresentationIso hX hU f A) 0
  obtain ⟨N, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE K 0
  let M := (homologyFunctor _ 0).obj K
  let j : M ≅ N := (homologyFunctor _ 0).mapIso e ≪≫
    (singleFunctorCompHomologyFunctorIso _ 0).app N
  have hM := (affineObstruction_smooth_chart A hX hU.isAlgebraicStack hf).2
  refine ⟨_, dmModulePullback_preserves_isFiniteLocallyFree g hX hY M hM, ?_⟩
  rw [dmModulePullback_def]
  let φ := inducedEtaleRingedToposMorphism g hX hY
  have := singlePullbackIsIsoOfFiniteLocallyFree _ _ φ M hM
  exact ⟨(dmStackDerivedPullback g hX hY).mapIso (e ≪≫ (singleFunctor _ 0).mapIso j.symm) ≪≫
    asIso (ringedToposSinglePullbackComparison φ 0 M)⟩

end HodgeAtoms.Stack
