module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.faithfulness.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map.additive.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_etale_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.represent
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.carrier_weight_splitting
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.module_restriction.abstract
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.bundle_projectors

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.carrier_weight_family
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.module_restriction.projection_equivariance
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2


/-- The weights on any finite list covering the support of a moving module lift to
a complete family of orthogonal bundle retracts, with the prescribed images. -/
theorem exists_weight_image_family {k : Type} [Field k]
    (F : FppfSliceStack (Spec (CommRingCat.of k))) (hF : IsSeparatedDMFiniteType (OnBase F))
    (H : DifferentialStackModules (OnBase F).X)
    (hLF : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (OnBase F).X.toSchPseudofunctor)) H)
    (hH : (SheafOfModules.isQuasicoherent
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (OnBase F).X.toSchPseudofunctor))) H)
    (lin : DmStackModuleLinearization (Spec (CommRingCat.of k))
      (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin 1))).X hF.1
      (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin 1))) F)
      (groupSchemeActionProduct_isDeligneMumford
        (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin 1))) (OnBase F) hF.1)
      (groupSchemeActionTriple_isDeligneMumford
        (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin 1))) (OnBase F) hF.1)
      H)
    (h0 : IsZero (moduleWeightSubsheaf 1 F hF.1 H hH lin 1))
    (D : StackFiniteLocallyFreeModule (OnBase F).X)
    (eps : (SheafOfModules.restrictScalars (structureSheafComparison (OnBase F).X).hom).obj
      (stackFiniteLocallyFree_toEtale D) ≅ H)
    (l : List (Fin 1 →₀ ℤ))
    (hc : ∀ χ, χ ≠ 0 → χ ∉ l → IsZero
      (moduleWeightSubsheaf 1 F hF.1 H hH lin (Multiplicative.ofAdd χ))) :
    let e := fun i : Fin 1 →₀ ℤ => moduleWeightProjector 1 F hF.1 H hH lin (Multiplicative.ofAdd i)
    ∃ (B : (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase F).X) (t : ∀ i, Retract (B i).carrier D.carrier),
      (∀ i j, i ≠ j → (t i).i ≫ (t j).r = 0) ∧
      (∑ i ∈ l.toFinset, (t i).r ≫ (t i).i) = 𝟙 _ ∧
      (∀ i, (SheafOfModules.restrictScalars (structureSheafComparison (OnBase F).X).hom).map
        (stackFiniteLocallyFree_toEtaleMap ((t i).r ≫ (t i).i)) = eps.hom ≫ e i ≫ eps.inv) ∧
      ∀ i, Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison (OnBase F).X).hom).obj
        (stackFiniteLocallyFree_toEtale (B i)) ≅ moduleWeightSubsheaf 1 F hF.1 H hH lin (Multiplicative.ofAdd i)) := by
  classical
  let I := Fin 1 →₀ ℤ
  intro e
  have ho (i j : I) : e i ≫ e j = if i = j then e i else 0 := by
    refine (moduleWeightProjector_comp_ite H hH lin (Multiplicative.ofAdd i)
      (Multiplicative.ofAdd j)).trans ?_
    split_ifs with h h' h'
    · rfl
    · exact (h' h).elim
    · exact (h h').elim
    · rfl
  have hs (i : I) (hi : i ∉ l.toFinset) : e i = 0 := by
    have hz : IsZero (image (e i)) := by
      by_cases h : i = 0
      · subst i
        exact h0
      · exact hc i h (fun h => hi (List.mem_toFinset.mpr h))
    rw [← image.fac (e i)]
    exact (congrArg (factorThruImage (e i) ≫ ·)
      (hz.eq_of_src (image.ι (e i)) 0)).trans comp_zero
  have hsum : ∑ i ∈ l.toFinset, e i = 𝟙 H := by
    have : IsIso (Sigma.desc fun χ : ULift.{1} I => image.ι (e (Equiv.ulift χ))) :=
      (splitTorus_moduleWeightProjectors 1 F hF.1).2.2.2.1 H hH lin
    apply (cancel_epi (Sigma.desc fun χ : ULift.{1} I => image.ι (e (Equiv.ulift χ)))).mp
    refine Sigma.hom_ext _ _ fun j => ?_
    simp only [← Category.assoc, Sigma.ι_comp_desc]
    apply (cancel_epi (factorThruImage (e (Equiv.ulift j)))).mp
    rw [← Category.assoc, ← Category.assoc, image.fac, Category.comp_id, Preadditive.comp_sum]
    simp only [ho, Finset.sum_ite_eq]
    split
    · rfl
    · exact (hs _ (by assumption)).symm
  exact exists_carrier_weight_family (OnBase F) hF.1 hF.2.2 D H eps
    l.toFinset e (fun i => (ho i i).trans (ite_eq_left rfl)) (fun i j hij => (ho i j).trans (ite_eq_right hij))
    hsum (fun i => ((splitTorus_moduleWeightProjectors 1 F hF.1).2.2.2.2.2.1 H hLF hH lin).1
      (Multiplicative.ofAdd i))

end HodgeAtoms
