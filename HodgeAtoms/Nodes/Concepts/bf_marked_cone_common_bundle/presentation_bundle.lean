module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_assembly
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_assembly.api
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_rank
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.dualModules
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.flat_pullback_sections
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.dual_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_module_pullback_rank
import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.proper_pushforward_compat.restrict_scalars_cancel_iso
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
import HodgeAtoms.Nodes.def.chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge

import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.dual_marking
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_etale
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic

import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_rank
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.double_rank
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.globalTwoTermPresentation.api
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.dual_terms_etale
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.f_side_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.modulePullback_preserves_finiteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence_public.IsConePresentationChart.general.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {k : Type} [Field k]
  (F : Pseudofunctor (LocallyDiscrete (Over (Spec (CommRingCat.of k)))ᵒᵖ) Cat.{0, 1})
  (hF : ∀ U : (Over (Spec (CommRingCat.of k)))ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
  (hStk : F.IsStack (Scheme.fppfTopology.over (Spec (CommRingCat.of k))))
  (site : @StackBigFlatSite (Spec (CommRingCat.of k)) F (fun T => hF (op T)))

set_option quotPrecheck false
local notation "Msl" => (StackOver.ofSlice F hF hStk).X
local notation "Rfl" => site.structureSheafAsSmall.{0, 1, 1}
local notation "Rsl" => structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
local notation "basePts" => sliceExtensionTotalComparison F ⋙ (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)
local notation "comm(" X ")" => SheafOfModules.restrictScalars (structureSheafComparison X).hom

local notation "FlatMod" => SheafOfModules.{1} (ringCatSheaf Rfl)
local notation "pts(" e ")" => Pseudofunctor.CoGrothendieck.map (Bicategory.Equivalence.inv e) ⋙ basePts
attribute [local instance] smallEtaleHasDerivedCategory CategoryTheory.uliftCategory



attribute [local instance] etaleSite_hasPullbacks

set_option backward.isDefEq.respectTransparency false in
theorem markedReferencePresentation
    {X B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    {r₁ r₀ : ℕ} (G : BehrendFantechiConeWitness hX hB p E r₁ r₀)
    (hM : IsDeligneMumford Msl)
    (e : Bicategory.Equivalence (Msl).toSchPseudofunctor X.X.toSchPseudofunctor) :
    let K := (dmStackDerivedPullback e.hom hX.1 hM).obj (DerivedCategory.Q.obj E.resolution)
    ∃ Q : GlobalTwoTermPresentation Msl hM K,
      Nonempty (comm(Msl).obj (stackFiniteLocallyFree_toEtale
        (stackFiniteLocallyFree_pullback e.hom G.M₀)) ≅ Q.zero.dual) ∧
      Nonempty (comm(Msl).obj (stackFiniteLocallyFree_toEtale
        (stackFiniteLocallyFree_pullback e.hom G.M₁)) ≅ Q.neg.dual) := by
  intro K
  let P₀ := globalTwoTermPresentationOfResolution hX hB p E
  let φ := inducedEtaleRingedToposMorphism e.hom hX.1 hM
  let T := Sheaf.modulePullback (structureSheafCommRing X.X.toSchPseudofunctor) Rsl φ
  let Q : GlobalTwoTermPresentation Msl hM K :=
    { neg := T.obj P₀.neg
      zero := T.obj P₀.zero
      differential := T.map P₀.differential
      neg_locallyFree := HodgeAtoms.Stack.modulePullback_preserves_isFiniteLocallyFree φ P₀.neg_locallyFree
      zero_locallyFree := HodgeAtoms.Stack.modulePullback_preserves_isFiniteLocallyFree φ P₀.zero_locallyFree
      iso := pullbackPresentationIso e.hom hX.1 hM P₀ }
  have b₀ : comm(X.X).obj (stackFiniteLocallyFree_toEtale G.M₀) ≅ P₀.zero.dual := by
    dsimp only [P₀]
    rw [globalTwoTermPresentationOfResolution_zero_eq]
    exact G.dualIso₀
  have b₁ : comm(X.X).obj (stackFiniteLocallyFree_toEtale G.M₁) ≅ P₀.neg.dual := by
    dsimp only [P₀]
    rw [globalTwoTermPresentationOfResolution_neg_eq]
    exact G.dualIso₁
  let i₀ := dualTermIso hX.1 hM e.hom G.M₀ P₀.zero P₀.zero_locallyFree b₀
  let i₁ := dualTermIso hX.1 hM e.hom G.M₁ P₀.neg P₀.neg_locallyFree b₁
  exact ⟨Q, ⟨i₀⟩, ⟨i₁⟩⟩

set_option backward.isDefEq.respectTransparency false in
theorem markedDualDoubleIso
    (hM : IsDeligneMumford Msl)
    (v : Sheaf.RingedToposMorphism Rsl Rfl)
    [HasDerivedCategory.{1} (FlatMod)]
    {K : DerivedCategory (SheafOfModules.{1} (ringCatSheaf Rsl))}
    (P Q : GlobalTwoTermPresentation Msl hM K) :
    let L := Sheaf.modulePullback Rsl Rfl v
    let d := fun Y : GlobalTwoTermPresentation Msl hM K => Arrow.mk
      (L.map ((MonoidalClosed.pre Y.differential).app (SheafOfModules.unit (ringCatSheaf Rsl))))
    Nonempty (DerivedCategory.Q.obj ((cochainDoubleFunctor _ 0).obj (d P)) ≅
      DerivedCategory.Q.obj ((cochainDoubleFunctor _ 0).obj (d Q))) := by
  intro L d
  obtain ⟨zP⟩ := exists_derivedDual_realization (F := F) (hF := hF) (hStk := hStk) site hM v K P
  obtain ⟨zQ⟩ := exists_derivedDual_realization (F := F) (hF := hF) (hStk := hStk) site hM v K Q
  let dual := DmStackDualComplex F hF hStk site hM v (HodgeAtoms.derivedSheafMonoidalClosedData Rfl)
  exact ⟨zP ≪≫ dual.mapIso P.iso.symm.op ≪≫ dual.mapIso Q.iso.op ≪≫ zQ.symm⟩

set_option backward.isDefEq.respectTransparency false in
theorem rankData_of_dual_presentations
    (hM : IsDeligneMumford Msl)
    (v : Sheaf.RingedToposMorphism Rsl Rfl)
    [HasDerivedCategory.{1} (FlatMod)]
    {K : DerivedCategory (SheafOfModules.{1} (ringCatSheaf Rsl))}
    (P Q : GlobalTwoTermPresentation Msl hM K) {r₁ r₀ : ℕ} :
    let L := Sheaf.modulePullback Rsl Rfl v
    (∃ s : (L.obj P.neg.dual).LocalGeneratorsData.{1}, s.IsLocallyFreeData ∧
      ∀ i, Nonempty ((s.generators i).I ≃ Fin r₁)) →
    (∃ s : (L.obj Q.neg.dual).LocalGeneratorsData.{1}, s.IsLocallyFreeData ∧
      ∀ i, Nonempty ((s.generators i).I ≃ Fin r₁)) →
    (∃ s : (L.obj Q.zero.dual).LocalGeneratorsData.{1}, s.IsLocallyFreeData ∧
      ∀ i, Nonempty ((s.generators i).I ≃ Fin r₀)) →
    (∃ s : (L.obj P.zero.dual).LocalGeneratorsData.{1}, s.IsLocallyFreeData ∧
      ∀ i, Nonempty ((s.generators i).I ≃ Fin r₀)) := by
  intro L h₁ a₁ a₀
  have hf := isFiniteLocallyFree_dual_of_frames (R := Rsl) P.zero P.zero_locallyFree
  obtain ⟨iso⟩ := markedDualDoubleIso F hF hStk site hM v P Q
  let d (Y : GlobalTwoTermPresentation Msl hM K) := Arrow.mk
    (L.map ((MonoidalClosed.pre Y.differential).app (SheafOfModules.unit (ringCatSheaf Rsl))))
  exact rankData_of_derivedDouble (R := Rfl) (d P) (d Q) iso
    (HodgeAtoms.Stack.modulePullback_preserves_isFiniteLocallyFree v hf) h₁ a₁ a₀

set_option backward.isDefEq.respectTransparency false in
theorem markedPresentationBundle
    {X B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    {r₁ r₀ : ℕ} (G : BehrendFantechiConeWitness hX hB p E r₁ r₀)
    (hM : IsDeligneMumford Msl)
    (v : Sheaf.RingedToposMorphism Rsl Rfl)
    (hv : IsCanonicalBigFlatToSmallEtaleRingedTopos F hF hStk site hM v)
    (e : Bicategory.Equivalence (Msl).toSchPseudofunctor X.X.toSchPseudofunctor)
    [HasDerivedCategory.{1} (FlatMod)]
    (P : GlobalTwoTermPresentation Msl hM ((dmStackDerivedPullback e.hom hX.1 hM).obj
      (DerivedCategory.Q.obj E.resolution))) :
    let L := Sheaf.modulePullback Rsl Rfl v
    ∀ s : G.M₁.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅
        (pts(e)).op ⋙ (L.obj P.neg.dual).val.presheaf,
      IsLinearFlatMarking F hF hStk site e G.M₁ (L.obj P.neg.dual) s →
      ∃ N : StackFiniteLocallyFreeModule X.X, EtaleModuleHasRank (stackFiniteLocallyFree_toEtale N) r₀ ∧
        ∃ t : N.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅
            (pts(e)).op ⋙ (L.obj P.zero.dual).val.presheaf,
          IsLinearFlatMarking F hF hStk site e N (L.obj P.zero.dual) t := by
  intro L s hs
  obtain ⟨Q, ⟨i₀⟩, ⟨i₁⟩⟩ := markedReferencePresentation F hF hStk hX hB p E G hM e
  have a₀ := flatRank_of_bundleIso F hF hStk site hM v hv _ r₀
    (stackFiniteLocallyFree_pullback_rank e.hom G.M₀ r₀ G.V₀.rank_eq) (L.mapIso i₀)
  have a₁ := flatRank_of_bundleIso F hF hStk site hM v hv _ r₁
    (stackFiniteLocallyFree_pullback_rank e.hom G.M₁ r₁ G.V₁.rank_eq) (L.mapIso i₁)
  have h₁ := markedFlatRank F hF hStk site hM v hv e G.M₁ r₁ G.V₁.rank_eq _ s hs
  have hf := isFiniteLocallyFree_dual_of_frames (R := Rsl) P.zero P.zero_locallyFree
  refine markedZeroBundle F hF hStk site hX.1 hM v hv e P.zero.dual hf r₀ ?_
  exact rankData_of_dual_presentations F hF hStk site hM v P Q h₁ a₁ a₀

end HodgeAtoms.Stack
