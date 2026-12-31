module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_scheme_site_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_etale_cotangent_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import StacksFrontier.Cotangent.Spaces.ModelCotangentAffineSections
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleSmallModelRingedTopos
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_scheme_site_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.space_cotangent_homology_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.scheme_site_extension_quasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_etale_cotangent_complex.api
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet
import StacksFrontier.Cotangent.Spaces.ModelCotangentDerivedCoherent
import StacksFrontier.Homology.DerivedCategory.MapHomologyIso
import StacksFrontier.AlgebraicGeometry.Quot.SmallEtaleSpacesEtaleDerivedComparison
import StacksFrontier.CategoryTheory.Sites.AbelianSheafificationExistence
import StacksFrontier.AlgebraicGeometry.Spaces.ModulesAbelian

public section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

local notation "Oₑ[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "DMₛ[" W "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W)
local notation "Hₑ[" i "]" =>
  HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i
set_option quotPrecheck false in
local notation "modelH[" V "," t "," B "," hV "," hW "," i "]" =>
  (Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquiv B V hV
    (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject B V hV hW t))).inverse.obj
    ((Stacks.AlgebraicGeometry.Space.modelRingedToposHom
      ((Stacks.AlgebraicGeometry.schemeSpaceMap (Over.homMk (ObjectProperty.homMk t)
        (by exact congrArg ObjectProperty.homMk (Category.comp_id t)))) :
        Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject B V hV hW t) ⟶
          Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject B V hV hV (𝟙 V)))).cotangentComplex.homology i)

set_option quotPrecheck false in
local notation "Ysp[" B "," V "," hV "," hW "," t "]" =>
  Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject B V hV hW t)
set_option quotPrecheck false in
local notation "fSpace[" V "," t "," B "," hV "," hW "]" =>
  (Stacks.AlgebraicGeometry.schemeSpaceMap (Over.homMk (ObjectProperty.homMk t)
    (by exact congrArg ObjectProperty.homMk (Category.comp_id t))) :
    Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject B V hV hW t) ⟶
      Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject B V hV hV (𝟙 V)))

attribute [local instance high]
  Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

set_option backward.isDefEq.respectTransparency false in
/-- For any morphism of schemes `t : W ⟶ V`, there exist a big fppf site containing `V` and `W`
and a scheme-site module comparison whose extension functor identifies the small-model cotangent
complex homology with the cohomology of `dmEtaleCotangentComplex (schemeStackMap t)` in every
degree. -/
@[blueprint "relative_dm_cotangent_scheme_site_comparison_exists"]
theorem relativeDmCotangent_schemeSiteComparison_exists
    {W V : Scheme.{u}} (t : W ⟶ V) :
    ∃ (B : Stacks.AlgebraicGeometry.BigFppfSite.{u})
      (hV : B.Contains V) (hW : B.Contains W)
      (C : RelativeDmCotangentSchemeSiteComparison t B hV hW),
      ∀ (i : ℤ)
        [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf Oₑ[schemeStack W]))],
        Nonempty ((Hₑ[i]).obj (dmEtaleCotangentComplex (schemeStackMap t)
          DMₛ[W] DMₛ[V]) ≅
          C.G.obj (modelH[V, t, B, hV, hW, i])) := by
  obtain ⟨B, hB⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_containing.{u}
    ({V, W} : Set Scheme.{u})
  have hV : B.Contains V := hB V (Set.mem_insert V {W})
  have hW : B.Contains W := hB W (Set.mem_insert_of_mem V (Set.mem_singleton W))
  have hEadd := schemeSiteExtensionFunctor_additive t B hV hW
  have hEeq := schemeSiteExtensionFunctor_isEquivalence t B hV hW
  obtain ⟨ePush⟩ := schemeSiteExtensionFunctor_pushforwardIso t B hV hW
  let H := Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B V hV
    (Ysp[B, V, hV, hW, t]).obj (Ysp[B, V, hV, hW, t]).property
  have hLfl := Stacks.SheafOfModules.CoherentLift.preservesFiniteLimits_liftModuleFunctor H
  have hLz : (Stacks.SheafOfModules.CoherentLift.liftModuleFunctor H).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_preserves_terminal_object
  have hLadd : (Stacks.SheafOfModules.CoherentLift.liftModuleFunctor H).Additive :=
    Functor.additive_of_preserves_binary_products _
  have hGadd : (Stacks.SheafOfModules.CoherentLift.liftModuleFunctor H ⋙
      schemeSiteExtensionFunctor t B hV hW).Additive := inferInstance
  refine ⟨B, hV, hW,
    { G := Stacks.SheafOfModules.CoherentLift.liftModuleFunctor H ⋙
        schemeSiteExtensionFunctor t B hV hW
      additive := hGadd
      geometric := by
        intro T Y H' R J Z D F
        exact ⟨schemeSiteIsContinuous t B hV hW, (schemeSitePsi t B hV hW).hom, inferInstance,
          fun C s => schemeSitePsi_apply t B hV hW C s,
          ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ ePush ≪≫
            Functor.rightUnitor _⟩⟩
      preservesQuasicoherent := fun M hM =>
        schemeSiteExtensionFunctor_liftModule_isQuasicoherent t B hV hW M hM },
    fun i _ => ?_⟩
  obtain ⟨hFz, ⟨eCot⟩⟩ := schemeSiteExtensionFunctor_cotangentIso t B hV hW
  obtain ⟨eHom⟩ := spaceCotangentComplex_homology_liftIso fSpace[V, t, B, hV, hW] i
  have hEfl : Limits.PreservesFiniteLimits (schemeSiteExtensionFunctor t B hV hW) := inferInstance
  have hEfc : Limits.PreservesFiniteColimits (schemeSiteExtensionFunctor t B hV hW) :=
    inferInstance
  rw [dmEtaleCotangentComplex_eq]
  exact ⟨(HomologicalComplexUpToQuasiIso.homologyFunctorFactors _ (ComplexShape.up ℤ) i).app _ ≪≫
    (HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) i).mapIso eCot ≪≫
    (Stacks.StacksDraft.DerivedCategoryHomology.mapHomologicalComplexHomologyIso
      (schemeSiteExtensionFunctor t B hV hW) (ComplexShape.up ℤ) i).app _ ≪≫
    (schemeSiteExtensionFunctor t B hV hW).mapIso (eHom ≪≫
      (Stacks.SheafOfModules.CoherentLift.liftModuleFunctor H).mapIso
        (Stacks.AlgebraicGeometry.Space.spaceCotangentComplexHomologyIso
          fSpace[V, t, B, hV, hW] i))⟩

end HodgeAtoms.Stack
