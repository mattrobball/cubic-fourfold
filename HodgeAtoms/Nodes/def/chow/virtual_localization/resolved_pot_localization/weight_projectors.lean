module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.torus_trivial_action
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.weight_detection
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_presentation_helpers.finite_weights
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_transfer.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.weight_projectors_detection_apply
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.weight_projectors_sum
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed

/-! # The weight projectors of a moving linearized bundle -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

/-- Let `L` be an additive functor and let orthogonal idempotents of `H` sum to the identity. An
endomorphism `α` of `L H` which on the image of each of them is given by some endomorphism
commutes with the images of the idempotents. -/
theorem map_idempotent_comm_of_apply {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    [Preadditive D] (L : C ⥤ D) [L.Additive] {I : Type*} [DecidableEq I] {H : C}
    (e : I → (H ⟶ H)) (ho : ∀ i j, e i ≫ e j = if i = j then e i else 0) (s : Finset I)
    (hs : ∀ i ∉ s, e i = 0) (hsum : ∑ i ∈ s, e i = 𝟙 H) (α : L.obj H ⟶ L.obj H)
    (m : I → (L.obj H ⟶ L.obj H)) (hd : ∀ i, α ≫ L.map (e i) = L.map (e i) ≫ m i) (i : I) :
    L.map (e i) ≫ α = α ≫ L.map (e i) := by
  have hj (j : I) : (L.map (e i) ≫ α) ≫ L.map (e j) =
      if i = j then L.map (e i) ≫ m i else 0 := by
    rw [Category.assoc, hd, ← Category.assoc, ← L.map_comp, ho]
    split_ifs with h
    · rw [h]
    · rw [L.map_zero, zero_comp]
  rw [hd]
  by_cases hi : i ∈ s
  · calc L.map (e i) ≫ α = (L.map (e i) ≫ α) ≫ L.map (∑ j ∈ s, e j) := by
          rw [hsum, L.map_id, Category.comp_id]
      _ = ∑ j ∈ s, if i = j then L.map (e i) ≫ m i else 0 := by
          rw [L.map_sum, Preadditive.comp_sum]
          exact Finset.sum_congr rfl fun j _ => hj j
      _ = L.map (e i) ≫ m i := by rw [Finset.sum_ite_eq, if_pos hi]
  · rw [hs i hi, L.map_zero, zero_comp, zero_comp]

/-- A linearized finite locally free module without zero weight for the trivial action of a split
torus is the sum of finitely many weight projectors of nonzero characters. On the image of each
of them the linearization is multiplication by the monomial of the character, and the
linearization commutes with them. -/
theorem exists_moving_weightProjectors {k : Type u} [Field k] {r : ℕ}
    {F : FppfSliceStack (Spec (CommRingCat.of k))} (hF : IsSeparatedDMFiniteType (OnBase F))
    (H : DifferentialStackModules (OnBase F).X)
    (hLF : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (OnBase F).X.toSchPseudofunctor)) H)
    (hH : (SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (OnBase F).X.toSchPseudofunctor))) H)
    (lin : DmStackModuleLinearization (Spec (CommRingCat.of k))
      (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))).X hF.1
      (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) F)
      (groupSchemeActionProduct_isDeligneMumford
        (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)
      (groupSchemeActionTriple_isDeligneMumford
        (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)
      H)
    (h0 : IsZero (moduleWeightSubsheaf r F hF.1 H hH lin 1)) :
    let T := splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))
    let p := groupSchemeActionProjectionPseudofunctor T.X (OnBase F)
    let hP := groupSchemeActionProduct_isDeligneMumford T (OnBase F) hF.1
    let L := dmModulePullback p hF.1 hP
    let M := L.obj H
    let α : M ≅ M := lin.lin ≪≫
      (dmModulePullbackCongr hF.1 hP (trivialDmStackGroupAction_smul_eq_proj T F)).app H
    ∃ (s : Finset (TauCeti.SplitTorus.characterGroup (Fin r)))
      (e : TauCeti.SplitTorus.characterGroup (Fin r) → (H ⟶ H)),
      1 ∉ s ∧ (∀ i, e i ≫ e i = e i) ∧ ∑ i ∈ s, e i = 𝟙 H ∧
      (∀ i, α.hom ≫ L.map (e i) = L.map (e i) ≫ (λ_ M).inv ≫
        (splitTorusMonomialMultiplication (OnBase F) i ▷ M) ≫ (λ_ M).hom) ∧
      ∀ i, L.map (e i) ≫ α.hom = α.hom ≫ L.map (e i) := by
  classical
  have hadd : (dmModulePullback
        (groupSchemeActionProjectionPseudofunctor
          (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))).X (OnBase F)) hF.1
        (groupSchemeActionProduct_isDeligneMumford
          (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)).Additive :=
    dmModulePullback_additive _ hF.1 _
  -- `obtain` is very slow on stack goals; use `elim`.
  refine (exists_moving_weightProjector_sum hF H hLF hH lin h0).elim fun s h => ?_
  have hd := moving_weight_detection_apply hF H hH lin
  refine ⟨s, fun i => moduleWeightProjector r F hF.1 H hH lin i, h.1,
    fun i => (h.2.1 i i).trans (if_pos rfl), h.2.2.2, hd, ?_⟩
  exact map_idempotent_comm_of_apply _ (fun i => moduleWeightProjector r F hF.1 H hH lin i) h.2.1 s
    h.2.2.1 h.2.2.2 _ _ hd

end HodgeAtoms
