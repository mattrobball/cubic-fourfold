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

public import HodgeAtoms.Nodes.Concepts.cech_derived_pullback_to_dm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cech_low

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

attribute [local instance] cechSiteHasDerivedCategory

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency true in
/-- Pull the canonical cotangent comparison of a Cartesian square to a
DM stack mapping to the new source, then descend along its augmentation. -/
theorem bigJFixed_middle_pull
    {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    (A : RelativeDmCotangentPresentation f) (A' : RelativeDmCotangentPresentation f')
    (hX : IsAlgebraicStack X) (hX' : IsAlgebraicStack X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    {W : StackInGroupoids.{u}} (hW : IsDeligneMumford W) (a : SmoothAtlas W.toSchPseudofunctor)
    (l : representedSmoothCech W hW.isAlgebraicStack a ⟶ representedSmoothCech X' hX' A'.source)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing W.toSchPseudofunctor)))]
 
    (p : representedSmoothCech X' hX' A'.source ⟶ representedSmoothCech X hX A.source) :
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let idX' : X'.toSchPseudofunctor ⟶ X'.toSchPseudofunctor := 𝟙 _
    let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
    let idS' : S'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor := 𝟙 _
    let hIdX := stackIdentity_isRepresentable X
    let hIdX' := stackIdentity_isRepresentable X'
    let hIdS := stackIdentity_isRepresentable S
    let hIdS' := stackIdentity_isRepresentable S'
    let cellF := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm
    let cellF' := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm
    let d := relativeCechSquareSourceMap hS hX idS idX
      hIdS hIdX f f cellF A.base A.source A.chartMap A.chartComm
    let d' := relativeCechSquareSourceMap hS' hX' idS' idX'
      hIdS' hIdX' f' f' cellF' A'.base A'.source A'.chartMap A'.chartComm
    ∀ κ : (Sheaf.ringedToposTotalLeftPullback.{u + 1} _ _ (Ringed p)).obj
        (ringedToposCotangentComplex.{u + 1} (Ringed d)) ⟶
        ringedToposCotangentComplex.{u + 1} (Ringed d'),
      ((∀ i : ℤ, -2 < i → Epi ((DerivedCategory.homologyFunctor _ i).map κ)) ∧
       (∀ i : ℤ, -2 + 1 < i → Mono ((DerivedCategory.homologyFunctor _ i).map κ))) →
    let F := Sheaf.ringedToposTotalLeftPullback.{u + 1} _ _ (Ringed l)
    let G := unboundedTotalDirectImage (relativeCotangentAugmentation hW.isAlgebraicStack
      (𝟙 W.toSchPseudofunctor) (stackIdentity_isRepresentable W) a hW)
    IsIso ((DerivedCategory.homologyFunctor _ 0).map (G.map (F.map κ))) ∧
      Epi ((DerivedCategory.homologyFunctor _ (-1)).map (G.map (F.map κ))) := by
  intro idX idX' idS idS' hIdX hIdX' hIdS hIdS' cellF cellF' d d' κ hk F G
  have hK := (Sheaf.ringedToposTotalLeftPullback_structures _ _ (Ringed p)).2.1 0 _
    (ringedToposCotangentComplex_isLE.{u + 1} (Ringed d))
  have qc := simplicialDerivedPullback_isQuasicoherent_cohomology p
    (ringedToposCotangentComplex.{u + 1} (Ringed d))
    (relativeCotangentTotal_cohomology_isQuasicoherent_algebraic A hX hS)
    (fun k n φ => representedSmoothCech_modulePullback_exact X hX A.source k n φ)
    (fun k n φ => representedSmoothCech_modulePullback_exact X' hX' A'.source k n φ)
  exact bigJFixed_cech_low hX' hW A'.source a l κ hK
    (ringedToposCotangentComplex_isLE.{u + 1} (Ringed d')) qc
    (relativeCotangentTotal_cohomology_isQuasicoherent_algebraic A' hX' hS') hk

end HodgeAtoms
