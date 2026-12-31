module

public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.obstruction_rank.cotangent_degree_restriction
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_pullback_to_dm
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_over
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_degree_module_restriction
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.obstruction_rank.two_term.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_quasicoherent_counit_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.simplicial_derived_pullback_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_total_qc_weak_serre
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.mappingCocone_single_zero_map_terms
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.mappingCocone_single_zero_map_support
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothAtlasSplitPair.api
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothRelativeCotangentOnCech.api
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_pullback_to_dm.simplicial_smooth_cotangent
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_pullback_to_dm.levelwise_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_restriction_source.cotangentComplexPushforwardDerivedIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.etale_cotangent_complex_is_qc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeRestrictionStructureMapCompat
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.child2.homology_commute
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.obstruction_rank.smooth_relative_cotangent_cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.represented_smooth_cech_module_pullback_exact
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardExactCocontinuous

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u w

local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)
local notation "SpaceMap" m:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom m : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory

/-- The augmentation counit is invertible on the shifted pullback of the smooth
relative cotangent model to the source Čech nerve. -/
theorem bigJFixed_smooth_counit
    {X B : StackInGroupoids.{u}} {S₀ : Scheme.{u}}
    (g : StackInGroupoids.Hom X B) (h : StackInGroupoids.Hom B (schemeStack S₀))
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B)
    (hS : IsAlgebraicStack (schemeStack S₀)) (hSm : IsSmoothOver ⟨B, h⟩)
    (pG : RelativeDmCotangentPresentation g)
    (aS : SmoothAtlas (schemeStack S₀).toSchPseudofunctor)
    (k : pG.base.U ⟶ aS.U)
    (comm : SchemeMap k ≫ aS.map ≅ pG.base.map ≫ h)
    (hlift : IsSmoothAtlasLift h aS pG.base k comm) :
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) pG.source hX
    let K := (Sheaf.ringedToposTotalLeftPullback _ _ (Ringed (presentationCechMap hX hB pG))).obj
      (DerivedCategory.Q.obj (smoothRelativeCotangentOnCech h hB hS aS pG.base k comm))
    IsIso ((Sheaf.derivedPullbackDirectImageAdjunction.{u + 1} _ _ ε).derivedAdj.counit.app
      (K⟦(1 : ℤ)⟧)) := by
  classical
  let ε := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
    (stackIdentity_isRepresentable X) pG.source hX
  let K0 : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
        (representedSmoothCech B hB pG.base)))) :=
    DerivedCategory.Q.obj (smoothRelativeCotangentOnCech h hB hS aS pG.base k comm)
  let K : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
        (representedSmoothCech X hX.isAlgebraicStack pG.source)))) :=
    (Sheaf.ringedToposTotalLeftPullback _ _
      (Ringed (presentationCechMap hX hB pG))).obj K0
  have hK0le : K0.IsLE 1 := by
    let t := smoothAtlasCechMap h hB hS aS pG.base k comm
    let D := smoothAtlasSplitPair h hB hS aS pG.base k comm
    have htS : ∀ n, smoothSpaceHom (t.app n) :=
      smoothAtlasCechMap_smooth h hB hSm aS pG.base k comm hlift
    have hAug := (simplicial_smooth_cotangent_comparison t htS).1
    obtain ⟨M, m, _, ⟨eC⟩⟩ :=
      cechCotangentCochainSplit_exists_twoTerm_iso t D.p₁ D.p₂ D.d D.hd₁ D.hd₂ D.ht hAug
    let G := CochainComplex.mappingCocone
      ((CochainComplex.singleFunctor (SheafOfModules.{u + 1} (ringCatSheaf
        (SimplicialSpaceEtaleSite.structureSheaf
          (representedSmoothCech B hB pG.base)))) 0).map m)
    have hGle : G.IsLE 1 := by
      rw [CochainComplex.isLE_iff]
      intro i hi
      exact HomologicalComplex.ExactAt.of_isZero
        (mappingCocone_single_zero_map_support m i (by omega) (by omega))
    have hQle : (DerivedCategory.Q.obj G).IsLE 1 :=
      (DerivedCategory.isLE_Q_obj_iff G 1).2 hGle
    rw [DerivedCategory.isLE_iff] at hQle
    have hK0eq : K0 = DerivedCategory.Q.obj
        (cechCotangentCochainSplit t D.p₁ D.p₂ D.d D.hd₁ D.hd₂ D.ht) := by
      dsimp only [K0, D, t]
      rw [smoothRelativeCotangentOnCech_eq]
    rw [hK0eq, DerivedCategory.isLE_iff]
    intro i hi
    exact Limits.IsZero.of_iso (hQle i hi)
      ((DerivedCategory.homologyFunctor _ i).mapIso eC)
  have hK : K.IsLE 1 :=
    (Sheaf.ringedToposTotalLeftPullback_structures _ _
      (Ringed (presentationCechMap hX hB pG))).2.1 1 K0 hK0le
  have hqcK0 : ∀ i : ℤ, SheafOfModules.isQuasicoherent
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
        (representedSmoothCech B hB pG.base)))
      ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i).obj K0) :=
    smoothRelativeCotangentOnCech_cohomology_isQuasicoherent
      h hB hS hSm aS pG.base k comm hlift
  have hqc : ∀ i : ℤ, SheafOfModules.isQuasicoherent
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
        (representedSmoothCech X hX.isAlgebraicStack pG.source)))
      ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i).obj K) := by
    have h := simplicialDerivedPullback_isQuasicoherent_cohomology
      (presentationCechMap hX hB pG) K0 hqcK0
      (fun k n φ => representedSmoothCech_modulePullback_exact B hB pG.base k n φ)
      (fun k n φ => representedSmoothCech_modulePullback_exact X hX.isAlgebraicStack pG.source k n φ)
    exact h
  have hle : (K⟦(1 : ℤ)⟧).IsLE 0 := by
    rw [DerivedCategory.isLE_iff] at hK ⊢
    intro i hi
    exact Limits.IsZero.of_iso (hK (1 + i) (by omega))
      (((DerivedCategory.homologyFunctor _ 0).shiftIso 1 i (1 + i) rfl).app K)
  refine relativeCechQuasicoherentCounitIso hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
    (stackIdentity_isRepresentable X) pG.source hX (K⟦(1 : ℤ)⟧) 0 hle ?_
    (Sheaf.derivedPullbackDirectImageAdjunction.{u + 1} _ _ ε).derivedAdj
  intro i
  exact (SheafOfModules.isQuasicoherent.{u + 1, u + 1, u + 1} (ringCatSheaf
    (SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech X hX.isAlgebraicStack pG.source)))).prop_of_iso
    (((DerivedCategory.homologyFunctor _ 0).shiftIso 1 i (1 + i) rfl).app K).symm (hqc (1 + i))

end HodgeAtoms.Stack
