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

/-! # Projectors of a bundle from projectors of its étale module -/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A splitting of a bundle endomorphism on the small étale site lifts to a splitting on
the stack with the prescribed small étale image. -/
theorem exists_carrier_weight_splitting {S : Scheme.{0}} [CompactSpace S] (Y : StackOver S)
    (hY : IsDeligneMumford Y.X) (hft : dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (E : StackFiniteLocallyFreeModule Y.X) (M : DifferentialStackModules Y.X)
    (ε : (SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).obj
      (stackFiniteLocallyFree_toEtale E) ≅ M)
    (N : DifferentialStackModules Y.X)
    (hN : SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing Y.X.toSchPseudofunctor)) N)
    (s : Retract N M) (f : E.carrier ⟶ E.carrier)
    (hf : (SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).map
        (stackFiniteLocallyFree_toEtaleMap f) = ε.hom ≫ (s.r ≫ s.i) ≫ ε.inv) :
    ∃ (B : StackFiniteLocallyFreeModule Y.X) (t : Retract B.carrier E.carrier),
      t.r ≫ t.i = f ∧ Nonempty ((SheafOfModules.restrictScalars
        (structureSheafComparison Y.X).hom).obj (stackFiniteLocallyFree_toEtale B) ≅ N) := by
  obtain ⟨B, ⟨δ⟩⟩ := exists_represents_of_isFiniteLocallyFree hY N hN
  let R := (sheafRestrictEquiv.{1} (structureSheafComparison Y.X)).functor
  have : R.IsEquivalence :=
    (sheafRestrictEquiv.{1} (structureSheafComparison Y.X)).isEquivalence_functor
  obtain ⟨a, ha⟩ := R.map_surjective (δ.hom ≫ s.i ≫ ε.inv)
  obtain ⟨b, hb⟩ := R.map_surjective (ε.hom ≫ s.r ≫ δ.inv)
  obtain ⟨i, hi⟩ := stackFiniteLocallyFree_toEtaleMap_surjective Y hY hft B E a
  obtain ⟨r, hr⟩ := stackFiniteLocallyFree_toEtaleMap_surjective Y hY hft E B b
  have hir : i ≫ r = 𝟙 _ := by
    apply stackFiniteLocallyFree_toEtaleMap_injective hY B B
    apply R.map_injective
    rw [stackFiniteLocallyFree_toEtaleMap_comp, hi, hr, stackFiniteLocallyFree_toEtaleMap_id,
      R.map_comp, ha, hb, R.map_id]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, s.retract_assoc, Iso.hom_inv_id]
  refine ⟨B, ⟨i, r, hir⟩, ?_, ⟨δ⟩⟩
  change r ≫ i = f
  apply stackFiniteLocallyFree_toEtaleMap_injective hY E E
  apply R.map_injective
  rw [stackFiniteLocallyFree_toEtaleMap_comp, hi, hr, R.map_comp, ha, hb]
  refine Eq.trans ?_ hf.symm
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

end HodgeAtoms
