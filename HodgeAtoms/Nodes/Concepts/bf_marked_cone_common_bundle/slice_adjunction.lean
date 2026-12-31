module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import Mathlib.Algebra.Category.Grp.Ulift
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.flat_pullback_sections
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.dual_sections.equivalence_sections

public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.dual_sections
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso

import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_unit
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.exact_marking
import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_precomp.is_equivalence
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DirectImageFullyFaithful
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleIdIso
public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory


theorem markedUnitOfEquivalence {A B C : Type*} [Category* A] [Category* B] [Category* C]
    (U : A ≌ B) {P : B ⥤ C} {Q : C ⥤ B} (a : P ⊣ Q)
    {M : A} {T : B} (i : U.functor.obj M ≅ T) (h : IsIso (a.unit.app T)) :
    IsIso ((U.toAdjunction.comp a).unit.app M) := by
  have h' : IsIso (a.unit.app (U.functor.obj M)) := by
    have he : a.unit.app (U.functor.obj M) =
        i.hom ≫ a.unit.app T ≫ (P ⋙ Q).map i.inv := by
      rw [← Category.assoc, ← Functor.id_map i.hom, a.unit.naturality, Category.assoc,
        ← Functor.map_comp, i.hom_inv_id, (P ⋙ Q).map_id, Category.comp_id]
    rw [he]
    infer_instance
  rw [Adjunction.comp_unit_app]
  change IsIso (U.unitIso.hom.app M ≫ U.inverse.map (a.unit.app (U.functor.obj M)))
  infer_instance

variable {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
  (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
  (hStk : F.IsStack (Scheme.fppfTopology.over S))
  (site : @StackBigFlatSite S F (fun T => hF (op T)))

set_option quotPrecheck false
local notation "Msl" => (StackOver.ofSlice F hF hStk).X
local notation "Rfl" => site.structureSheafAsSmall.{0, 1, 1}
local notation "Rsl" => structureSheafCommRing (sliceExtension F)
local notation "basePts" => sliceExtensionTotalComparison F ⋙ (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)
local notation "comm(" X ")" => SheafOfModules.restrictScalars (structureSheafComparison X).hom

theorem markedSliceAdjunction {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (hM : IsDeligneMumford Msl)
    (v : Sheaf.RingedToposMorphism Rsl Rfl)
    (hv : IsCanonicalBigFlatToSmallEtaleRingedTopos F hF hStk site hM v)
    (e : Bicategory.Equivalence (Msl).toSchPseudofunctor X.toSchPseudofunctor) :
    let b := Pseudofunctor.CoGrothendieck.map e.inv ⋙ basePts
    let L := comm(X) ⋙ Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
      Rsl (inducedEtaleRingedToposMorphism e.hom hX hM) ⋙ Sheaf.modulePullback Rsl Rfl v
    ∃ (R : SheafOfModules.{1} (ringCatSheaf Rfl) ⥤
        SheafOfModules.{1} (structureSheaf X.toSchPseudofunctor))
      (hR : R.PreservesZeroMorphisms) (a : L ⊣ R),
      (∀ M : StackFiniteLocallyFreeModule X, IsIso (a.unit.app (stackFiniteLocallyFree_toEtale M))) ∧
      ∀ (Z : ShortComplex (SheafOfModules.{1} (ringCatSheaf Rfl))),
        Z.ShortExact → ∀ N : StackFiniteLocallyFreeModule X,
        (N.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅ b.op ⋙ Z.X₁.val.presheaf) →
        (letI := hR; (Z.map R).ShortExact) := by
  intro b L
  let T := Sheaf.modulePullback.{1} (structureSheafCommRing X.toSchPseudofunctor)
    Rsl (inducedEtaleRingedToposMorphism e.hom hX hM)
  let T' := Sheaf.modulePullback.{1} Rsl (structureSheafCommRing X.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism e.inv hM hX)
  let W := CategoryTheory.Equivalence.mk T T'
    ((etaleModuleCompIso e.hom e.inv hX hM hX).symm ≪≫
      etaleModuleTwoIso e.counit hX hX ≪≫ etaleModuleIdIso X hX).symm
    ((etaleModuleCompIso e.inv e.hom hM hX hM).symm ≪≫
      etaleModuleTwoIso e.unit.symm hM hM ≪≫ etaleModuleIdIso Msl hM)
  let U := (comm(X)).asEquivalence.trans W
  let a := Sheaf.modulePullbackDirectImageAdjunction Rsl Rfl v
  have : (Sheaf.moduleDirectImage v).IsRightAdjoint := a.isRightAdjoint
  have : (Sheaf.moduleDirectImage v).Additive := Functor.additive_of_preserves_binary_products _
  refine ⟨Sheaf.moduleDirectImage v ⋙ U.inverse, inferInstance, U.toAdjunction.comp a, ?_, ?_⟩
  · intro M
    have hiso := stackFiniteLocallyFree_etalePullbackComparison_iso e.hom hX hM M
    exact markedUnitOfEquivalence U a
      (@asIso _ _ _ _ (stackFiniteLocallyFree_etalePullbackComparison e.hom hX hM M) hiso)
      (isIso_unit_flatPullback_bundle F hF hStk site hM v hv (stackFiniteLocallyFree_pullback e.hom M))
  intro Z hZ N c
  have hg : (Pseudofunctor.CoGrothendieck.map e.inv).IsEquivalence :=
    coGrothendieckMap_isEquivalence e.inv (fun a => by
      rw [← e.appEquivalence_inverse a]
      infer_instance)
  have h := shortExact_of_marked_kernel F hF hStk site hM v hv Z hZ (X := X) e.inv hg N c
  have := h.mono_f
  have := h.epi_g
  exact h.map U.inverse

end HodgeAtoms.Stack
