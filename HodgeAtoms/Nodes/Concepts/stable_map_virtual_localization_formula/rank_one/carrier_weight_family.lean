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

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- Orthogonal projectors on the étale module with locally free images lift to a family of
bundle retracts, preserving the images and the identity decomposition. -/
theorem exists_carrier_weight_family {S : Scheme.{0}} [CompactSpace S] (Y : StackOver S)
    (hY : IsDeligneMumford Y.X) (hft : dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (E : StackFiniteLocallyFreeModule Y.X) (M : DifferentialStackModules Y.X)
    (ε : (SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).obj
      (stackFiniteLocallyFree_toEtale E) ≅ M) {I : Type*} (s : Finset I) (e : I → (M ⟶ M))
    (he : ∀ i, e i ≫ e i = e i) (ho : ∀ i j, i ≠ j → e i ≫ e j = 0)
    (hs : ∑ i ∈ s, e i = 𝟙 M)
    (hl : ∀ i, SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing Y.X.toSchPseudofunctor)) (image (e i))) :
    ∃ (B : I → StackFiniteLocallyFreeModule Y.X) (t : ∀ i, Retract (B i).carrier E.carrier),
      (∀ i j, i ≠ j → (t i).i ≫ (t j).r = 0) ∧
      (∑ i ∈ s, (t i).r ≫ (t i).i) = 𝟙 _ ∧
      (∀ i, (SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).map
        (stackFiniteLocallyFree_toEtaleMap ((t i).r ≫ (t i).i)) = ε.hom ≫ e i ≫ ε.inv) ∧
      ∀ i, Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).obj
        (stackFiniteLocallyFree_toEtale (B i)) ≅ image (e i)) := by
  obtain ⟨f, -, hf, hfe⟩ := exists_carrier_projectors Y hY hft E M ε s e he hs
  have split (i : I) : ∃ (B : StackFiniteLocallyFreeModule Y.X) (t : Retract B.carrier E.carrier),
      t.r ≫ t.i = f i ∧ Nonempty ((SheafOfModules.restrictScalars
        (structureSheafComparison Y.X).hom).obj (stackFiniteLocallyFree_toEtale B) ≅ image (e i)) := by
    obtain ⟨r, -, hr⟩ := exists_imageRetract (e i) (he i)
    exact exists_carrier_weight_splitting Y hY hft E M ε _ (hl i) r (f i)
      (by rw [hr]; exact hfe i)
  choose B t ht hB using split
  refine ⟨B, t, ?_, (Finset.sum_congr rfl (fun i _ => ht i)).trans hf,
    fun i => by rw [ht]; exact hfe i, hB⟩
  intro i j hij
  have hz : f i ≫ f j = 0 := by
    let R := (sheafRestrictEquiv.{1} (structureSheafComparison Y.X)).functor
    have : R.IsEquivalence :=
      (sheafRestrictEquiv.{1} (structureSheafComparison Y.X)).isEquivalence_functor
    have : R.Additive := R.additive_of_preserves_binary_products
    have hz := stackFiniteLocallyFree_toEtaleMap_add (0 : E.carrier ⟶ E.carrier) 0
    rw [add_zero] at hz
    apply stackFiniteLocallyFree_toEtaleMap_injective hY E E
    rw [stackFiniteLocallyFree_toEtaleMap_comp, left_eq_add.mp hz]
    apply R.map_injective
    rw [R.map_comp, R.map_zero]
    change (SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).map _ ≫
      (SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).map _ = _
    rw [hfe, hfe]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc (e i) (e j),
      ho i j hij, zero_comp, comp_zero]
  rw [← ht i, ← ht j] at hz
  have h := congrArg (fun a => (t i).i ≫ a ≫ (t j).r) hz
  simpa only [Category.assoc, Retract.retract_assoc, Retract.retract, Category.comp_id,
    zero_comp, comp_zero] using h

end HodgeAtoms
