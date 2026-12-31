module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentPullbackToDmOfSquare
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
public import HodgeAtoms.Nodes.Concepts.lisse_etale_relative_cotangent_public.representedSmoothCech
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cone_degree_cancel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentPullbackToDmOfSquare.cotangentPullbackToDmOfSquare_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.relative_dm_cotangent_total_homology_epi_mono
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.relativeCotangentAugmentation_homology_totalLeftPullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.algebraicCechTotal_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.simplicial_derived_pullback_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.represented_smooth_cech_module_pullback_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_descent_counit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_module_pullback_conservative.relativeDmCotangentModulePullback_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_quasicoherent_counit_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangent_pullback_to_dm_homology

public noncomputable section

namespace HodgeAtoms
open HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Bicategory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1

universe u

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

set_option backward.isDefEq.respectTransparency false in
/-- Pull a low-degree comparison on the algebraic intermediate stack to
the source chart, then descend it along the DM augmentation. -/
theorem bigJFixed_cech_low
    {X Y : StackInGroupoids.{u}} (hX : IsAlgebraicStack X) (hY : IsDeligneMumford Y)
    (a : SmoothAtlas X.toSchPseudofunctor) (b : SmoothAtlas Y.toSchPseudofunctor)
    (p : representedSmoothCech Y hY.isAlgebraicStack b ⟶ representedSmoothCech X hX a)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
        (representedSmoothCech Y hY.isAlgebraicStack b))))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech X hX a))))]
    {K L : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech X hX a))))}
    (κ : K ⟶ L) (hK : K.IsLE 0) (hL : L.IsLE 0)
    (qcK : ∀ i : ℤ, SheafOfModules.isQuasicoherent
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech X hX a)))
      ((DerivedCategory.homologyFunctor _ i).obj K))
    (qcL : ∀ i : ℤ, SheafOfModules.isQuasicoherent
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech X hX a)))
      ((DerivedCategory.homologyFunctor _ i).obj L))
    (h : (∀ i : ℤ, -2 < i → Epi ((DerivedCategory.homologyFunctor _ i).map κ)) ∧
      (∀ i : ℤ, -2 + 1 < i → Mono ((DerivedCategory.homologyFunctor _ i).map κ))) :
    let F := Sheaf.ringedToposTotalLeftPullback.{u + 1} _ _ (Ringed p)
    let G := unboundedTotalDirectImage (relativeCotangentAugmentation hY.isAlgebraicStack
      (𝟙 Y.toSchPseudofunctor) (stackIdentity_isRepresentable Y) b hY)
    IsIso ((DerivedCategory.homologyFunctor _ 0).map (G.map (F.map κ))) ∧
      Epi ((DerivedCategory.homologyFunctor _ (-1)).map (G.map (F.map κ))) := by
  intro F G
  have hs := Sheaf.ringedToposTotalLeftPullback_structures _ _ (Ringed p)
  obtain ⟨cs, hT⟩ := hs.1
  letI : F.CommShift ℤ := cs
  haveI : F.IsTriangulated := hT
  have hp := homology_epi_mono_map_of_isLE F (-2) (hs.2.1 (-2)) κ h.1 h.2
  have counit (A : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech X hX a)))))
      (ha : A.IsLE 0) (qc : ∀ i : ℤ, SheafOfModules.isQuasicoherent
        (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech X hX a)))
        ((DerivedCategory.homologyFunctor _ i).obj A)) :
      IsIso ((Sheaf.derivedPullbackDirectImageAdjunction.{u + 1} _ _
        (relativeCotangentAugmentation hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
          (stackIdentity_isRepresentable Y) b hY)).derivedAdj.counit.app (F.obj A)) := by
    have hq := simplicialDerivedPullback_isQuasicoherent_cohomology p A qc
      (fun k n φ => representedSmoothCech_modulePullback_exact X hX a k n φ)
      (fun k n φ => representedSmoothCech_modulePullback_exact Y hY.isAlgebraicStack b k n φ)
    exact relativeCechQuasicoherentCounitIso hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable Y) b hY (F.obj A) 0 (hs.2.1 0 A ha) hq _
  obtain ⟨-, he, hm⟩ := augmentationDirectImage_homology_epi_mono hY b (F.map κ)
    (counit K hK qcK) (counit L hL qcL) (hs.2.1 0 K hK) hp
  exact ⟨@isIso_of_mono_of_epi _ _ _ _ _ _ (hm 0 (by decide)) (he 0 (by decide)),
    he (-1) (by decide)⟩

end HodgeAtoms
