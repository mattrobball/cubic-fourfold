module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.conormalSurjectionPullback
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.conormalSurjectionPullback.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.shiftedStablePair
public import HodgeAtoms.Nodes.Concepts.normal_cone_bundle_virtual_pullback
import HodgeAtoms.Nodes.Concepts.normal_cone_bundle_virtual_pullback.first_chern
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.addCommGroupAdditiveCharacter
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.addCommGroupAdditiveCharacter.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import HodgeAtoms.Nodes.«def».chow.torus_character_line
public import HodgeAtoms.Nodes.Concepts.moving_pullback_at_mixed_pair
import HodgeAtoms.Nodes.Concepts.moving_pullback_at_mixed_pair.api
import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772

import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.rank_one
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_module_has_rank_one_is_invertible
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.addCommGroupAdditiveCharacter.coefficient_map.chern
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap.identity.api
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_quotient_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.carrier_iso
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_proper_cap_public.equivariantChowProperCap
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_refined_gysin_public.equivariantChowRefinedGysin.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.transport
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_localization_trivializing_open_finite_over_open
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.twist_iter

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory DirectSum Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "inc[" Z ", " i "]" => DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup Z j) i

/-- The virtual pullback given by an embedding of the normal cone in a bundle commutes
with the first Chern operation of a rank-one module on the ambient stack. -/
private theorem ordinary_firstChern_comm_normalConeBundleVirtualPullback
    {W Z : StackOver (Spec (CommRingCat.of k))} {w : StackOver.Hom W Z}
    {hW : IsSeparatedDMFiniteType W} {s : ℕ} {E : StackFiniteLocallyFreeModule W.X}
    (G : NormalConeEmbeddingInBundle w hW s E) (hZ : IsSeparatedDMFiniteType Z)
    (L : StackFiniteLocallyFreeModule Z.X)
    (hL : ∀ (x : Z.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (L.pullback x).rank t = 1)
    (b : ℤ) (α : rationalChowGroup Z.X (b + 1)) :
    normalConeBundleVirtualPullback G hZ b
        (rationalChowReindex (X := Z.X) (by omega : b + 1 - 1 = b)
          (chernOperationsDMStacks Z hZ L 1 hL 1 (b + 1) α)) =
      rationalChowReindex (X := W.X) (by omega : b + 1 - (s : ℤ) - 1 = b - (s : ℤ))
        (chernOperationsDMStacks W hW (stackFiniteLocallyFree_pullback w.left L) 1
          (fun x t => hL ((Pseudofunctor.CoGrothendieck.map w.left).obj x) t) 1
          (b + 1 - (s : ℤ)) (normalConeBundleVirtualPullback G hZ (b + 1) α)) := by
  have hLW : ∀ (x : W.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_pullback w.left L).pullback x).rank t = 1 :=
    fun x t => hL ((Pseudofunctor.CoGrothendieck.map w.left).obj x) t
  have : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Z.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale L) :=
    etaleModuleHasRank_one_isInvertible _ (stackFiniteLocallyFree_toEtale_hasRank hZ.1 L 1 hL)
  have : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf W.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback w.left L)) :=
    etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank hW.1 _ 1 hLW)
  have h1 := (chernOperationsDMStacks_rank_one Z hZ L hL
    (stackFiniteLocallyFree_toEtale L) (Iso.refl _) (b + 1) α).1
  have h2 := (chernOperationsDMStacks_rank_one W hW (stackFiniteLocallyFree_pullback w.left L)
    hLW (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback w.left L))
    (Iso.refl _) (b + 1 - (s : ℤ)) (normalConeBundleVirtualPullback G hZ (b + 1) α)).1
  have key := normalConeBundleVirtualPullback_firstChern G hZ L hL b α
  rw [← h1, ← h2] at key
  exact key

/-- The cap of a homogeneous class with the degree-one generator of a character, computed
at a good pair. -/
theorem equivariantOpCap_characterGenerator_lof (Z : AffineEquivariantDMStack k r)
    (χ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))))
    (v : ℤ) (hZ : Nonempty (GeometricPoint Z.toStackOver.X))
    (a : EdidinGrahamStablePair (K := k) r v Z.toStackOver.chowDimension)
    (ha : Z.toStackOver.chowDimension - (v - 1) < (a.codim : ℤ))
    (hdeg : v + (a.pair.dimension : ℤ) - (r : ℤ) - 1 =
      v - 1 + (a.pair.dimension : ℤ) - (r : ℤ))
    (y : EquivariantChowGroup Z v) :
    let qZ := stackActionQuotientForget Tgrp Z.stack Z.action
    let L_Z := stackFiniteLocallyFree_pullback qZ.left
      (torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ)
    let hL_MZ : ∀ (x : (a.mixed qZ).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        ((stackFiniteLocallyFree_pullback (a.toQuotient qZ).left L_Z).pullback x).rank t = 1 :=
      fun x t => stackFiniteLocallyFree_pullback_rank _ _ 1
        (fun y' s' => stackFiniteLocallyFree_pullback_rank _ _ 1
          (fun z' s' => torusCharacterLine_rank χ z' s') y' s') x t
    equivariantOpCap Z (equivariantChowCoefficientMap Z (equivariantChowCharacterGenerator χ))
        (inc[Z, v] y) =
      inc[Z, v - 1]
        ((equivariantChowEval Z (v - 1) hZ
            ⟨a.codim, ha, a.pair, a.classifying, a.classifies⟩).symm
          (rationalChowReindex (X := (a.mixed qZ).X) hdeg
            (chernOperationsDMStacks (a.mixed qZ) ((Z.comparisons v).mixedDM a)
              (stackFiniteLocallyFree_pullback (a.toQuotient qZ).left L_Z) 1 hL_MZ 1
              (v + (a.pair.dimension : ℤ) - (r : ℤ))
              (equivariantChowEval Z v hZ a y)))) := by
  let qZ := stackActionQuotientForget Tgrp Z.stack Z.action
  let L_Z := stackFiniteLocallyFree_pullback qZ.left
    (torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ)
  have hL_MZ : ∀ (x : (a.mixed qZ).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_pullback (a.toQuotient qZ).left L_Z).pullback x).rank t = 1 := by
    intro x t
    exact stackFiniteLocallyFree_pullback_rank _ _ 1
      (fun y' s' => stackFiniteLocallyFree_pullback_rank _ _ 1
        (fun z' s' => torusCharacterLine_rank χ z' s') y' s') x t
  have hspec := Classical.choose_spec (equivariantChernOperations_compatible (K := k))
  have hOrd := hspec.1 _ ((Z.comparisons v).mixedDM a)
    (stackFiniteLocallyFree_pullback (a.toQuotient qZ).left L_Z) 1
    (v + (a.pair.dimension : ℤ) - (r : ℤ)) 1 hL_MZ
  rw [equivariantChowCoefficientMap_characterGenerator_eq_chernClass Z χ]
  have hcap : equivariantOpCap Z
        ⟨(equivariantChowChernClass Z L_Z 1).val,
          equivariantOperationalChowClass_mem_ring Z 1 (equivariantChowChernClass Z L_Z 1)⟩
        (inc[Z, v] y) = (equivariantChowChernClass Z L_Z 1).val
          (EquivariantChowTest.mk Z (𝟙 Z.action.action)) (inc[Z, v] y) := rfl
  have hEval := Classical.choose_spec (equivariantChowChernClass_exists Z L_Z 1)
    (EquivariantChowTest.mk Z (𝟙 Z.action.action)) v hZ a ha y
  refine hcap.trans ((congrArg (fun c => c.val (EquivariantChowTest.mk Z (𝟙 Z.action.action))
    (inc[Z, v] y)) (equivariantChowChernClass_eq_choose Z L_Z 1)).trans (hEval.trans ?_))
  refine congrArg (inc[Z, v - 1]) (congrArg (equivariantChowEval Z (v - 1) hZ
    ⟨a.codim, ha, a.pair, a.classifying, a.classifies⟩).symm
    (congrArg (rationalChowReindex (X := (a.mixed qZ).X) hdeg) ?_))
  obtain ⟨σ⟩ := stackActionQuotientMap_id_iso Tgrp Z.stack Z.action
  obtain ⟨e⟩ := pullback_carrier_iso_of_modification
    ((Bicategory.whiskerLeftIso (show (a.mixed (stackActionQuotientForget Tgrp Z.stack
        Z.action)).X.toSchPseudofunctor ⟶
        (stackActionQuotient Tgrp Z.stack Z.action).X.toSchPseudofunctor from (a.toQuotient
          (stackActionQuotientForget Tgrp Z.stack Z.action)).left) σ) ≪≫
      Bicategory.rightUnitor _).symm L_Z
  exact (LinearMap.congr_fun (hspec.2.2.2.2 _ ((Z.comparisons v).mixedDM a) _ _ 1
    (v + (a.pair.dimension : ℤ) - (r : ℤ)) ⟨e⟩) _).trans
    (LinearMap.congr_fun hOrd _)

/-- Existence of the cap with a character generator at a homogeneous class: the result is
homogeneous of degree `v - 1`. -/
theorem exists_equivariantOpCap_characterGenerator_lof (Z : AffineEquivariantDMStack k r)
    (χ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))))
    (v : ℤ) (y : EquivariantChowGroup Z v) :
    ∃ y' : EquivariantChowGroup Z (v - 1),
      equivariantOpCap Z (equivariantChowCoefficientMap Z (equivariantChowCharacterGenerator χ))
          (inc[Z, v] y) = inc[Z, v - 1] y' := by
  by_cases hZ : Nonempty (GeometricPoint Z.toStackOver.X)
  · have hc : ∀ (w : ℤ), w = Z.toStackOver.chowDimension - v ∨ w = Z.toStackOver.chowDimension - (v - 1) →
        w < ((max (max (Z.toStackOver.chowDimension - v)
          (Z.toStackOver.chowDimension - (v - 1))) 0).toNat + 1 : ℤ) := by
      have hcast : ((max (max (Z.toStackOver.chowDimension - v)
          (Z.toStackOver.chowDimension - (v - 1))) 0).toNat : ℤ) =
          max (max (Z.toStackOver.chowDimension - v)
            (Z.toStackOver.chowDimension - (v - 1))) 0 :=
        Int.toNat_of_nonneg (le_max_right _ _)
      intro w hw
      rw [hcast]
      rcases hw with rfl | rfl
      · have h1 : Z.toStackOver.chowDimension - v ≤ max (max (Z.toStackOver.chowDimension - v)
          (Z.toStackOver.chowDimension - (v - 1))) 0 :=
          le_trans (le_max_left _ _) (le_max_left _ _)
        omega
      · have h1 : Z.toStackOver.chowDimension - (v - 1) ≤ max (max (Z.toStackOver.chowDimension - v)
          (Z.toStackOver.chowDimension - (v - 1))) 0 :=
          le_trans (le_max_right _ _) (le_max_left _ _)
        omega
    have hcX := hc _ (Or.inl rfl)
    have hcX' := hc _ (Or.inr rfl)
    refine ⟨_, equivariantOpCap_characterGenerator_lof Z χ v hZ
      (mkStandardStablePair v _ ((max (max (Z.toStackOver.chowDimension - v)
        (Z.toStackOver.chowDimension - (v - 1))) 0).toNat + 1) hcX) hcX' (by omega) y⟩
  · have hsub := equivariantChowGroup_subsingleton Z v hZ
    have hy := Subsingleton.elim y 0
    refine ⟨0, ?_⟩
    rw [hy, map_zero (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup Z j) v)]
    exact (LinearMap.map_zero ((equivariantOpCap Z)
        (equivariantChowCoefficientMap Z (equivariantChowCharacterGenerator χ)))).trans
      (LinearMap.map_zero
        (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup Z j) (v - 1))).symm

/-- The character line on the action quotient pulls back to the mixed stage along the map
of action quotients with character line on the mixed stage of the good pair: the carriers
are isomorphic. -/
theorem mixed_characterLine_pullback_carrierIso {F X : AffineEquivariantDMStack k r}
    (i : F.action.action ⟶ X.action.action)
    (χ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))))
    {v : ℤ} (a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension)
    {s : ℕ} (stable : F.toStackOver.chowDimension - (v - (s : ℤ)) < (a.codim : ℤ)) :
    let qX := stackActionQuotientForget Tgrp X.stack X.action
    let qF := stackActionQuotientForget Tgrp F.stack F.action
    let E := torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ
    let w := stackActionMixedQuotientMapAlong Tgrp F.stack F.action a.classifying X.stack
      X.action i
    let L_MX := stackFiniteLocallyFree_pullback (a.toQuotient qX).left
      (stackFiniteLocallyFree_pullback qX.left E)
    let L_MF := stackFiniteLocallyFree_pullback ((shiftedStablePair s a stable).toQuotient qF).left
      (stackFiniteLocallyFree_pullback qF.left E)
    Nonempty ((stackFiniteLocallyFree_pullback w.left L_MX).carrier ≅ L_MF.carrier) := by
  let qX := stackActionQuotientForget Tgrp X.stack X.action
  let qF := stackActionQuotientForget Tgrp F.stack F.action
  let E := torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ
  let w := stackActionMixedQuotientMapAlong Tgrp F.stack F.action a.classifying X.stack
    X.action i
  let wL : (StackOver.twoFibreProduct (stackActionQuotientForget Tgrp F.stack F.action)
        a.classifying).X.toSchPseudofunctor ⟶ (StackOver.twoFibreProduct
          (stackActionQuotientForget Tgrp X.stack X.action) a.classifying).X.toSchPseudofunctor :=
    w.left
  let fMXL : (StackOver.twoFibreProduct (stackActionQuotientForget Tgrp X.stack X.action)
        a.classifying).X.toSchPseudofunctor ⟶
      (stackActionQuotient Tgrp X.stack X.action).X.toSchPseudofunctor := (a.toQuotient qX).left
  let qXL : (stackActionQuotient Tgrp X.stack X.action).X.toSchPseudofunctor ⟶
      ((quotientStackOver (Grp.X Tgrp) (Over.mk (𝟙 (Spec (CommRingCat.of k))))) :
      StackOver (Spec (CommRingCat.of k))).X.toSchPseudofunctor :=
    qX.left
  let fQL : (StackOver.twoFibreProduct (stackActionQuotientForget Tgrp F.stack F.action)
        a.classifying).X.toSchPseudofunctor ⟶
      (stackActionQuotient Tgrp F.stack F.action).X.toSchPseudofunctor :=
    ((shiftedStablePair s a stable).toQuotient qF).left
  let qFL : (stackActionQuotient Tgrp F.stack F.action).X.toSchPseudofunctor ⟶
      ((quotientStackOver (Grp.X Tgrp) (Over.mk (𝟙 (Spec (CommRingCat.of k))))) :
      StackOver (Spec (CommRingCat.of k))).X.toSchPseudofunctor :=
    qF.left
  let aCL : _ ⟶ ((quotientStackOver (Grp.X Tgrp) (Over.mk (𝟙 (Spec (CommRingCat.of k))))) :
      StackOver (Spec (CommRingCat.of k))).X.toSchPseudofunctor :=
    a.classifying.left
  obtain ⟨mod_snd, hmod_snd⟩ := stackActionMixedQuotientMapAlong_snd Tgrp F.stack F.action
    a.classifying X.stack X.action i
  obtain ⟨e_snd⟩ := nonempty_iso_of_modification_isIso mod_snd hmod_snd
  have e_maps : wL ≫ (fMXL ≫ qXL) ≅ fQL ≫ qFL :=
    Bicategory.whiskerLeftIso wL (twoFibreProductComm qXL aCL) ≪≫
      (Bicategory.associator wL _ aCL).symm ≪≫
      Bicategory.whiskerRightIso e_snd aCL ≪≫
        (twoFibreProductComm qFL aCL).symm
  obtain ⟨eD⟩ := pullback_carrier_iso_of_modification
    ((Bicategory.associator wL fMXL qXL).trans e_maps).symm E
  exact ⟨(stackFiniteLocallyFree_pullbackCompIso w.left (a.toQuotient qX).left
      (stackFiniteLocallyFree_pullback qX.left E)).trans
    ((stackFiniteLocallyFree_pullbackCompIso (w.left ≫ (a.toQuotient qX).left) qX.left E).trans
      (eD.trans (stackFiniteLocallyFree_pullbackCompIso
        ((shiftedStablePair s a stable).toQuotient qF).left qF.left E).symm))⟩


/-- Applying `movingPullbackAtMixedPair` evaluates, applies `normalConeBundleVirtualPullback`,
reindexes, and inverts evaluation in the shifted degree. -/
theorem movingPullbackAtMixedPair_eval {F X : AffineEquivariantDMStack k r}
    (i : F.action.action ⟶ X.action.action)
    (N₀ : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X)
    (s : ℕ) (v : ℤ) (hX : Nonempty (GeometricPoint X.toStackOver.X))
    (hF : Nonempty (GeometricPoint F.toStackOver.X))
    (a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension)
    (stable : F.toStackOver.chowDimension - (v - (s : ℤ)) < (a.codim : ℤ))
    (G : NormalConeEmbeddingInBundle
      (stackActionMixedQuotientMapAlong Tgrp F.stack F.action a.classifying X.stack X.action i)
      ((F.comparisons (v - (s : ℤ))).mixedDM (shiftedStablePair s a stable)) s
      (stackFiniteLocallyFree_pullback
        ((shiftedStablePair s a stable).toQuotient
          (stackActionQuotientForget Tgrp F.stack F.action)).left N₀))
    (z : EquivariantChowGroup X v) :
    movingPullbackAtMixedPair F X i N₀ s v hX hF a stable G z =
      (equivariantChowEval F (v - (s : ℤ)) hF (shiftedStablePair s a stable)).symm
        (rationalChowReindex (X := ((shiftedStablePair s a stable).mixed
            (stackActionQuotientForget Tgrp F.stack F.action)).X)
          (by omega : v + (a.pair.dimension : ℤ) - (r : ℤ) - (s : ℤ) =
            v - (s : ℤ) + (a.pair.dimension : ℤ) - (r : ℤ))
          (normalConeBundleVirtualPullback G ((X.comparisons v).mixedDM a)
            (v + a.pair.dimension - (r : ℤ)) ((equivariantChowEval X v hX a) z))) := by
  apply (equivariantChowEval F (v - (s : ℤ)) hF (shiftedStablePair s a stable)).injective
  rw [LinearEquiv.apply_symm_apply]
  exact movingPullbackAtMixedPair_eval_apply i N₀ s v hX hF a stable G z

/-- The virtual pullback given by an embedding of the normal cone in a bundle
commutes with the transport of rational Chow classes along an equality of degrees. -/
private theorem normalConeBundleVirtualPullback_reindex
    {W Z : StackOver (Spec (CommRingCat.of k))} {w : StackOver.Hom W Z}
    {hW : IsSeparatedDMFiniteType W} {s : ℕ} {E : StackFiniteLocallyFreeModule W.X}
    (G : NormalConeEmbeddingInBundle w hW s E) (hZ : IsSeparatedDMFiniteType Z)
    {m n : ℤ} (h : m = n) (z : rationalChowGroup Z.X m) :
    normalConeBundleVirtualPullback G hZ n (rationalChowReindex (X := Z.X) h z) =
      rationalChowReindex (X := W.X) (by omega : m - (s : ℤ) = n - (s : ℤ))
        (normalConeBundleVirtualPullback G hZ m z) := by
  subst h
  rw [rationalChowReindex_rfl, rationalChowReindex_rfl]

/-- The virtual pullback given by an embedding of the normal cone in a bundle commutes
with the first Chern operation of a rank-one module on the ambient stack; degree-`d` form. -/
private theorem ordinary_firstChern_comm_normalConeBundleVirtualPullback_deg
    {W Z : StackOver (Spec (CommRingCat.of k))} {w : StackOver.Hom W Z}
    {hW : IsSeparatedDMFiniteType W} {s : ℕ} {E : StackFiniteLocallyFreeModule W.X}
    (G : NormalConeEmbeddingInBundle w hW s E) (hZ : IsSeparatedDMFiniteType Z)
    (L : StackFiniteLocallyFreeModule Z.X)
    (hL : ∀ (x : Z.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (L.pullback x).rank t = 1)
    (d : ℤ) (α : rationalChowGroup Z.X d) :
    normalConeBundleVirtualPullback G hZ (d - 1)
        (chernOperationsDMStacks Z hZ L 1 hL 1 d α) =
      rationalChowReindex (X := W.X) (by omega : d - (s : ℤ) - 1 = d - 1 - (s : ℤ))
        (chernOperationsDMStacks W hW (stackFiniteLocallyFree_pullback w.left L) 1
          (fun x t => hL ((Pseudofunctor.CoGrothendieck.map w.left).obj x) t) 1
          (d - (s : ℤ)) (normalConeBundleVirtualPullback G hZ d α)) := by
  have hb1 : d - 1 + 1 = d := by omega
  have hbase := ordinary_firstChern_comm_normalConeBundleVirtualPullback G hZ L hL (d - 1)
    (rationalChowReindex (X := Z.X) hb1.symm α)
  have hLHS : rationalChowReindex (show d - 1 + 1 - 1 = d - 1 from by omega)
        (chernOperationsDMStacks Z hZ L 1 hL 1 (d - 1 + 1)
          (rationalChowReindex (X := Z.X) hb1.symm α))
      = chernOperationsDMStacks Z hZ L 1 hL 1 d α := by
    rw [chernOperationsDMStacks_rationalChowReindex Z hZ L 1 hL 1 hb1.symm α,
      rationalChowReindex_trans, rationalChowReindex_self]
  have hRHS : rationalChowReindex (show d - 1 + 1 - (s : ℤ) - 1 = d - 1 - (s : ℤ) from by omega)
        (chernOperationsDMStacks W hW (stackFiniteLocallyFree_pullback w.left L) 1
          (fun x t => hL ((Pseudofunctor.CoGrothendieck.map w.left).obj x) t) 1
          (d - 1 + 1 - (s : ℤ))
          (normalConeBundleVirtualPullback G hZ (d - 1 + 1)
            (rationalChowReindex (X := Z.X) hb1.symm α)))
      = rationalChowReindex (show d - (s : ℤ) - 1 = d - 1 - (s : ℤ) from by omega)
          (chernOperationsDMStacks W hW (stackFiniteLocallyFree_pullback w.left L) 1
            (fun x t => hL ((Pseudofunctor.CoGrothendieck.map w.left).obj x) t) 1
            (d - (s : ℤ)) (normalConeBundleVirtualPullback G hZ d α)) := by
    rw [normalConeBundleVirtualPullback_reindex G hZ hb1.symm α,
      chernOperationsDMStacks_rationalChowReindex W hW
        (stackFiniteLocallyFree_pullback w.left L) 1
        (fun x t => hL ((Pseudofunctor.CoGrothendieck.map w.left).obj x) t) 1
        (show d - (s : ℤ) = d - 1 + 1 - (s : ℤ) from by omega)
        (normalConeBundleVirtualPullback G hZ d α),
      rationalChowReindex_trans]
  calc normalConeBundleVirtualPullback G hZ (d - 1)
        (chernOperationsDMStacks Z hZ L 1 hL 1 d α)
      = normalConeBundleVirtualPullback G hZ (d - 1)
          (rationalChowReindex (X := Z.X) (show d - 1 + 1 - 1 = d - 1 from by omega)
            (chernOperationsDMStacks Z hZ L 1 hL 1 (d - 1 + 1)
              (rationalChowReindex (X := Z.X) hb1.symm α))) :=
        congrArg _ hLHS.symm
    _ = rationalChowReindex (X := W.X)
          (show d - 1 + 1 - (s : ℤ) - 1 = d - 1 - (s : ℤ) from by omega)
          (chernOperationsDMStacks W hW (stackFiniteLocallyFree_pullback w.left L) 1
            (fun x t => hL ((Pseudofunctor.CoGrothendieck.map w.left).obj x) t) 1
            (d - 1 + 1 - (s : ℤ))
            (normalConeBundleVirtualPullback G hZ (d - 1 + 1)
              (rationalChowReindex (X := Z.X) hb1.symm α))) := hbase
    _ = rationalChowReindex (X := W.X)
          (show d - (s : ℤ) - 1 = d - 1 - (s : ℤ) from by omega)
          (chernOperationsDMStacks W hW (stackFiniteLocallyFree_pullback w.left L) 1
            (fun x t => hL ((Pseudofunctor.CoGrothendieck.map w.left).obj x) t) 1
            (d - (s : ℤ)) (normalConeBundleVirtualPullback G hZ d α)) := hRHS

/-- Abstract mixed-stage commutation of first Chern operation with normal-cone bundle virtual
pullback, packaged with degree reindexing and carrier isomorphism so downstream callers need
not unfold stable-pair expressions. -/
theorem cap_comm_mixed_stage_eq
    {W Z : StackOver (Spec (CommRingCat.of k))} {w : StackOver.Hom W Z}
    {hW : IsSeparatedDMFiniteType W} (hZ : IsSeparatedDMFiniteType Z)
    {s : ℕ} {E : StackFiniteLocallyFreeModule W.X}
    (G : NormalConeEmbeddingInBundle w hW s E)
    (L_Z : StackFiniteLocallyFreeModule Z.X)
    (hL_Z : ∀ (x : Z.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (L_Z.pullback x).rank t = 1)
    (L_W : StackFiniteLocallyFreeModule W.X)
    (hL_W : ∀ (x : W.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (L_W.pullback x).rank t = 1)
    (eiso : Nonempty (L_W.carrier ≅ (stackFiniteLocallyFree_pullback w.left L_Z).carrier))
    {b b₁ c₁ c₂ dOut : ℤ}
    (hb : b - 1 = b₁) (hc₁ : b₁ - (s : ℤ) = c₁) (hOut₁ : c₁ = dOut)
    (hc₂ : b - (s : ℤ) = c₂) (hOut₂ : c₂ - 1 = dOut)
    (α : rationalChowGroup Z.X b) :
    rationalChowReindex (X := W.X) hOut₁
        (rationalChowReindex (X := W.X) hc₁
          (normalConeBundleVirtualPullback G hZ b₁
            (rationalChowReindex (X := Z.X) hb
              (chernOperationsDMStacks Z hZ L_Z 1 hL_Z 1 b α)))) =
      rationalChowReindex (X := W.X) hOut₂
        (chernOperationsDMStacks W hW L_W 1 hL_W 1 c₂
          (rationalChowReindex (X := W.X) hc₂
            (normalConeBundleVirtualPullback G hZ b α))) := by
  have hL_pb : ∀ (x : W.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_pullback w.left L_Z).pullback x).rank t = 1 :=
    fun x t => hL_Z ((Pseudofunctor.CoGrothendieck.map w.left).obj x) t
  have hspec2 := Classical.choose_spec (equivariantChernOperations_compatible (K := k))
  have hIso : chernOperationsDMStacks W hW L_W 1 hL_W 1 c₂
        (rationalChowReindex (X := W.X) hc₂ (normalConeBundleVirtualPullback G hZ b α)) =
      chernOperationsDMStacks W hW (stackFiniteLocallyFree_pullback w.left L_Z) 1 hL_pb 1 c₂
        (rationalChowReindex (X := W.X) hc₂ (normalConeBundleVirtualPullback G hZ b α)) := by
    rw [← hspec2.1 W hW L_W 1 c₂ 1 hL_W,
      ← hspec2.1 W hW (stackFiniteLocallyFree_pullback w.left L_Z) 1 c₂ 1 hL_pb,
      hspec2.2.2.2.2 W hW L_W (stackFiniteLocallyFree_pullback w.left L_Z) 1 c₂ eiso,
      hspec2.1 W hW (stackFiniteLocallyFree_pullback w.left L_Z) 1 c₂ 1 hL_pb]
  rw [normalConeBundleVirtualPullback_reindex G hZ hb,
    ordinary_firstChern_comm_normalConeBundleVirtualPullback_deg G hZ L_Z hL_Z b α,
    hIso,
    chernOperationsDMStacks_rationalChowReindex W hW
      (stackFiniteLocallyFree_pullback w.left L_Z) 1 hL_pb 1 hc₂,
    rationalChowReindex_trans, rationalChowReindex_trans, rationalChowReindex_trans,
    rationalChowReindex_trans]

end HodgeAtoms.Stack

