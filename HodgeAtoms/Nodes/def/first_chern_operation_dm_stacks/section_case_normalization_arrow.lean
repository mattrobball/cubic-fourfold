module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_global_section_order
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_global_arrow.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_restrict_arrow.api
public import Mathlib.CategoryTheory.Comma.Arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso

import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.map_section_arrow_iso

public section

open CategoryTheory CategoryTheory.MonoidalCategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

attribute [local irreducible] inducedEtaleRingedToposMorphism inducedEtaleGeometricMorphism
  structureSheafCommRing rationalSectionRepresentative.pullback

/-- The section obtained by restriction to an integral substack and pullback
of its representative to the normalization agrees, up to isomorphism of arrows,
with the direct étale module pullback along the composite. -/
theorem normalization_global_section_arrow
    {K : Type} [Field K] (X : StackOver (Spec (CommRingCat.of K))) (hX : IsDeligneMumford X.X)
    (F : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)))
    (s : 𝟙_ (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))) ⟶ F)
    (V : IntegralClosedSubstack X) (a : normalizationDatum X V) :
    let hV := (wholeIntegralClosedSubstack X V).isDeligneMumford
    let i := (ClosedSubstack.inclusionOver X V.W).left
    let L := (SheafOfModules.restrictScalars.{1} (structureSheafComparison X.X).inv).obj F
    let LV := restrictLineBundleToSubstack i hX hV L
    let LN := (SheafOfModules.restrictScalars.{1} (structureSheafComparison V.W.toStack).inv).obj LV
    let σLN := restrictScalarsSection V.W.toStack LV (restrictSectionToSubstack X hX F s V)
    let fPts := (points_map_continuous_existsUnique a.nu.left).choose
    let hfPts := (points_map_continuous_existsUnique a.nu.left).choose_spec.1.1
    let hfPtsEq := (points_map_continuous_existsUnique a.nu.left).choose_spec.1.2
    let hPullDense := fun A hOpen hDense =>
      normalization_points_dense_preimage X V a fPts hfPts hfPtsEq A hOpen hDense
    let Mq := rationalSectionPullbackTarget a.nu.left a.sourceWhole.isDeligneMumford hV LN
    let r := rationalSectionRepresentative.pullback a.nu.left a.sourceWhole.isDeligneMumford
      hV LN fPts hfPts hfPtsEq hPullDense (rationalSectionRepresentativeOfHom LN σLN)
    let R := SheafOfModules.restrictScalars.{1} (structureSheafComparison a.source.X).inv
    let Q := Sheaf.modulePullback.{1} (structureSheafCommRing X.X.toSchPseudofunctor)
      (structureSheafCommRing a.source.X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism (a.nu.left.vcomp i) hX a.sourceWhole.isDeligneMumford)
    ∃ σ : SheafOfModules.unit (structureSheaf a.source.X.toSchPseudofunctor) ⟶ Mq,
      Nonempty (Arrow.mk σ ≅ Arrow.mk (R.map (Q.map s))) ∧
      ∀ (A : AlgebraicSpaceEtaleObject a.source.X.toSchPseudofunctor) hA,
        (Mq.unitHomEquiv σ).val (op A) = r.sectionData.val (op ⟨A, hA⟩) := by
  intro hV i L LV LN σLN fPts hfPts hfPtsEq hPullDense Mq r R Q
  let hZ := a.sourceWhole.isDeligneMumford
  let ν : StackInGroupoids.Hom a.source.X V.W.toStack := a.nu.left
  let I := Sheaf.modulePullback.{1} (structureSheafCommRing X.X.toSchPseudofunctor)
    (structureSheafCommRing V.W.toStack.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism i hX hV)
  let P := Sheaf.modulePullback.{1} (structureSheafCommRing V.W.toStack.toSchPseudofunctor)
    (structureSheafCommRing a.source.X.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism ν hV hZ)
  obtain ⟨σ, ⟨e⟩, hσ⟩ := pullback_global_section_arrow ν hZ hV fPts hfPts hfPtsEq
    hPullDense LV (restrictSectionToSubstack X hX F s V)
  obtain ⟨d⟩ := restrictSectionToSubstack_arrow X hX F s V
  let c : Q ≅ I ⋙ P :=
    Sheaf.modulePullbackTwoIso.{1} (etaleRingedToposCompositionIso i ν hX hV hZ) ≪≫
      Sheaf.modulePullbackCompIso.{1} (inducedEtaleRingedToposMorphism i hX hV)
        (inducedEtaleRingedToposMorphism ν hV hZ)
  let j : Arrow.mk (Q.map s) ≅ Arrow.mk (P.map (I.map s)) :=
    Arrow.isoMk' _ _ (c.app _) (c.app F) (c.hom.naturality s).symm
  obtain ⟨w⟩ := map_section_arrow_iso P R (restrictSectionToSubstack X hX F s V) (I.map s) (Q.map s) d j.symm
  exact ⟨σ, ⟨e ≪≫ w⟩, hσ⟩

end HodgeAtoms.Stack
