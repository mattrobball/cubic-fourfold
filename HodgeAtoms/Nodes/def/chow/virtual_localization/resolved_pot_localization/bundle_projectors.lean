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

/-! # Projectors of a bundle from projectors of its étale module -/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Idempotent endomorphisms of the étale module of a bundle whose sum is the identity come from
idempotent endomorphisms of the bundle whose sum is the identity. -/
theorem exists_carrier_projectors {S : Scheme.{0}} [CompactSpace S] (Y : StackOver S)
    (hY : IsDeligneMumford Y.X) (hft : dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (E : StackFiniteLocallyFreeModule Y.X) (M : DifferentialStackModules Y.X)
    (ε : (SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).obj
      (stackFiniteLocallyFree_toEtale E) ≅ M) {I : Type*} (s : Finset I) (e : I → (M ⟶ M))
    (he : ∀ i, e i ≫ e i = e i) (hs : ∑ i ∈ s, e i = 𝟙 M) :
    ∃ f : I → (E.carrier ⟶ E.carrier), (∀ i, f i ≫ f i = f i) ∧ ∑ i ∈ s, f i = 𝟙 _ ∧
      ∀ i, (SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).map
        (stackFiniteLocallyFree_toEtaleMap (f i)) = ε.hom ≫ e i ≫ ε.inv := by
  classical
  let R := (sheafRestrictEquiv.{1} (structureSheafComparison Y.X)).functor
  have : R.IsEquivalence :=
    (sheafRestrictEquiv.{1} (structureSheafComparison Y.X)).isEquivalence_functor
  have : R.Additive := R.additive_of_preserves_binary_products
  have hR {a b : stackFiniteLocallyFree_toEtale E ⟶ stackFiniteLocallyFree_toEtale E}
      (h : R.map a = R.map b) : a = b := R.map_injective h
  have hex (i : I) : ∃ f : E.carrier ⟶ E.carrier,
      R.map (stackFiniteLocallyFree_toEtaleMap f) = ε.hom ≫ e i ≫ ε.inv := by
    obtain ⟨g, hg⟩ := R.map_surjective (ε.hom ≫ e i ≫ ε.inv)
    obtain ⟨f, hf⟩ := stackFiniteLocallyFree_toEtaleMap_surjective Y hY hft E E g
    exact ⟨f, (congrArg R.map hf).trans hg⟩
  choose f hf using hex
  let Φ : (E.carrier ⟶ E.carrier) →+
      (stackFiniteLocallyFree_toEtale E ⟶ stackFiniteLocallyFree_toEtale E) :=
    { toFun := stackFiniteLocallyFree_toEtaleMap
      map_zero' := by
        have h := stackFiniteLocallyFree_toEtaleMap_add (0 : E.carrier ⟶ E.carrier) 0
        rw [add_zero] at h
        exact left_eq_add.mp h
      map_add' := stackFiniteLocallyFree_toEtaleMap_add }
  refine ⟨f, fun i => ?_, ?_, hf⟩
  · apply stackFiniteLocallyFree_toEtaleMap_injective hY E E
    apply hR
    rw [stackFiniteLocallyFree_toEtaleMap_comp, R.map_comp, hf]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc (e i), he]
  · apply stackFiniteLocallyFree_toEtaleMap_injective hY E E
    apply hR
    have h : R.map (∑ i ∈ s, stackFiniteLocallyFree_toEtaleMap (f i)) =
        ∑ i ∈ s, ε.hom ≫ e i ≫ ε.inv := by
      rw [R.map_sum]
      exact Finset.sum_congr rfl fun i _ => hf i
    refine (congrArg R.map (map_sum Φ f s)).trans (h.trans ?_)
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, hs, Category.id_comp, ε.hom_inv_id,
      stackFiniteLocallyFree_toEtaleMap_id, R.map_id]
    rfl

/-- When the action map of an action groupoid equals the projection, a bundle on the quotient
inducing a linearization gives a cell between equal maps and the linearization read as an
automorphism of the pullback along the projection. -/
theorem exists_projection_linearization {F Q P : StackInGroupoids.{0}}
    (t : StackInGroupoids.Hom F Q) (p a : StackInGroupoids.Hom P F) (ha : a = p)
    (hF : IsDeligneMumford F) (hP : IsDeligneMumford P)
    (D : StackFiniteLocallyFreeModule Q) (M : DifferentialStackModules F)
    (ε : (SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback t D)) ≅ M)
    (cell : (p ≫ t : P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor) ≅ a ≫ t)
    (lin : (dmModulePullback p hF hP).obj M ≅ (dmModulePullback a hF hP).obj M)
    (h : IsQuotientModuleLinearization t p a hF hP D M ε cell lin) :
    ∃ cell₀ : (p ≫ t : P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor) ≅ p ≫ t,
      HEq cell₀ cell ∧
      IsTwoCartesianWithCell (F := F) (X := Q) (F' := P) (X' := F) t t p p cell₀ ∧
      IsQuotientModuleLinearization t p p hF hP D M ε cell₀
        (lin ≪≫ (dmModulePullbackCongr hF hP ha).app M) := by
  subst ha
  have hc := ((isQuotientModuleLinearization_iff _ _ _ _ _ _ _ _ _ _).mp h)
  obtain ⟨_, hcart, _⟩ := hc
  have hl : lin ≪≫ (dmModulePullbackCongr hF hP (rfl : a = a)).app M = lin := by
    rw [dmModulePullbackCongr_def]
    apply Iso.ext
    exact Category.comp_id lin.hom
  refine ⟨cell, HEq.rfl, hcart, ?_⟩
  rw [hl]
  exact h

end HodgeAtoms
