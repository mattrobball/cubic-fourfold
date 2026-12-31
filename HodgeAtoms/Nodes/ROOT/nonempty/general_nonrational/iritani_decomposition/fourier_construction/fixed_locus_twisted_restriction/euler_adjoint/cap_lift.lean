module

import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence

public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation.base.api
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.api
import HodgeAtoms.Nodes.«def».chow.equivariant_operational_chow_class_mem_ring
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_cap.api
import HodgeAtoms.Nodes.«def».chow.trivial_action_mixed_stage_projection.api
import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_localization_trivializing_open_finite_over_open
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.standard_pair_dimension.api
import HodgeAtoms.Nodes.Concepts.localized_homogeneous_chow_class.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap.identity.api
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homogeneous_operation
public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms.Stack

set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Base(" G ")" => StackOver.ofSlice (G).val (G).property.1 (G).property.2
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "inc[" Z ", " i "]" => DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Z v) i

/-- Whiskering a modification iso by a stack morphism gives isomorphic
pullback carriers. -/
theorem pullback_carrier_iso_of_whisker {W Y Z : StackInGroupoids.{0}} {q : W ⟶ Y} {a b : Y ⟶ Z}
    (σ : @Iso _ Pseudofunctor.StrongTrans.homCategory a b) (E : StackFiniteLocallyFreeModule Z) :
    Nonempty ((stackFiniteLocallyFree_pullback (q ≫ b) E).carrier ≅
      (stackFiniteLocallyFree_pullback (q ≫ a) E).carrier) :=
  pullback_carrier_iso_of_modification (f := q ≫ a) (g := q ≫ b)
    (Bicategory.whiskerLeftIso (show W.toSchPseudofunctor ⟶ Y.toSchPseudofunctor from q)
      (show @Iso _ Pseudofunctor.StrongTrans.homCategory
        (show Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from a)
        (show Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from b) from σ)) E

/-- The carrier of a bundle pulled back along the mixed projection is
isomorphic to its carrier pulled back along the quotient projection, for a
stable pair. -/
theorem bigJFixed_euler_cap_lift_carrier_iso {Wt : Finset ℤ}
    (H : FppfSliceStack S) (hH : IsSeparatedDMFiniteType (Base(H)))
    (ddesc : _) (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) H H
      (trivialCoherentAction (yonedaGrp.obj Tgrp) H.val) (𝟙 _) ddesc)
    (B : Wt → StackFiniteLocallyFreeModule (Base(H)).X) (j : Wt)
    (desc : _) (hdesc' : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) H H
      (trivialCoherentAction (yonedaGrp.obj Tgrp) H.val) (𝟙 _) desc)
    {v d : ℤ} (pair : EdidinGrahamStablePair (K := ℂ) 1 v d) :
    Nonempty ((stackFiniteLocallyFree_pullback
        (trivialActionMixedProjection 1 H hdesc' pair).left (B j)).carrier ≅
      (stackFiniteLocallyFree_pullback
        (pair.toQuotient (stackActionQuotientForget Tgrp H
          (trivialCoherentAction (yonedaGrp.obj Tgrp) H.val))).left
        (stackFiniteLocallyFree_pullback
          (trivialActionQuotientProjection Tgrp H ddesc hdesc).left (B j))).carrier) := by
  let ℱ := stackFiniteLocallyFree_pullback
    (pair.toQuotient (stackActionQuotientForget Tgrp H
      (trivialCoherentAction (yonedaGrp.obj Tgrp) H.val))).left
    (stackFiniteLocallyFree_pullback
      (trivialActionQuotientProjection Tgrp H ddesc hdesc).left (B j))
  obtain ⟨σ⟩ := trivialActionQuotientProjection_unique Tgrp H hdesc hdesc'
  have h1 := stackFiniteLocallyFree_pullbackCompIso
    (pair.toQuotient (stackActionQuotientForget Tgrp H
      (trivialCoherentAction (yonedaGrp.obj Tgrp) H.val))).left
    (trivialActionQuotientProjection Tgrp H ddesc hdesc).left (B j)
  have hσ' : @Iso _ Pseudofunctor.StrongTrans.homCategory
      ((pair.toQuotient (stackActionQuotientForget Tgrp H
          (trivialCoherentAction (yonedaGrp.obj Tgrp) H.val))).left ≫
        (trivialActionQuotientProjection Tgrp H ddesc hdesc).left)
      ((pair.toQuotient (stackActionQuotientForget Tgrp H
          (trivialCoherentAction (yonedaGrp.obj Tgrp) H.val))).left ≫
        (trivialActionQuotientProjection Tgrp H desc hdesc').left) :=
    Bicategory.whiskerLeftIso _ σ
  obtain ⟨h2⟩ : Nonempty ((stackFiniteLocallyFree_pullback
      ((pair.toQuotient (stackActionQuotientForget Tgrp H
          (trivialCoherentAction (yonedaGrp.obj Tgrp) H.val))).left ≫
        (trivialActionQuotientProjection Tgrp H desc hdesc').left) (B j)).carrier ≅
    (stackFiniteLocallyFree_pullback
      ((pair.toQuotient (stackActionQuotientForget Tgrp H
          (trivialCoherentAction (yonedaGrp.obj Tgrp) H.val))).left ≫
        (trivialActionQuotientProjection Tgrp H ddesc hdesc).left) (B j)).carrier) :=
    pullback_carrier_iso_of_modification hσ' (B j)
  have h3 : (pair.toQuotient (stackActionQuotientForget Tgrp H
        (trivialCoherentAction (yonedaGrp.obj Tgrp) H.val))).left ≫
      (trivialActionQuotientProjection Tgrp H desc hdesc').left =
    (trivialActionMixedProjection 1 H hdesc' pair).left :=
    (trivialActionMixedProjection_left 1 H hdesc' pair).symm
  exact ⟨(eqToIso (congrArg
    (fun f => (stackFiniteLocallyFree_pullback f (B j)).carrier) h3)).symm.trans
    (h2.trans h1.symm)⟩

/-- Evaluating the lift of the ordinary Chern operation at a stable pair
agrees, after the mixed Chern operation, with evaluation of the lift. -/
theorem bigJFixed_euler_cap_lift_eval {Wt : Finset ℤ}
    (H : FppfSliceStack S) (hH : IsSeparatedDMFiniteType (Base(H)))
    (ddesc : _) (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) H H
      (trivialCoherentAction (yonedaGrp.obj Tgrp) H.val) (𝟙 _) ddesc)
    (B : Wt → StackFiniteLocallyFreeModule (Base(H)).X) (j : Wt) (i : ℕ)
    (desc : _) (hdesc' : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) H H
      (trivialCoherentAction (yonedaGrp.obj Tgrp) H.val) (𝟙 _) desc)
    (v : ℤ) (a : rationalChowGroup (Base(H)).X v)
    (hZ : Nonempty (GeometricPoint (Base(H)).X))
    (pair : EdidinGrahamStablePair (K := ℂ) 1 v (Base(H)).chowDimension)
    (hr1 : 1 ≤ pair.pair.dimension)
    (hcc : (Base(H)).chowDimension - (v - (i : ℤ)) < (pair.codim : ℤ))
    (hM : IsSeparatedDMFiniteType
      (pair.mixed (stackActionQuotientForget Tgrp H
        (trivialCoherentAction (yonedaGrp.obj Tgrp) H.val))))
    (hiso : Nonempty ((stackFiniteLocallyFree_pullback
        (trivialActionMixedProjection 1 H hdesc' pair).left (B j)).carrier ≅
      (stackFiniteLocallyFree_pullback
        (pair.toQuotient (stackActionQuotientForget Tgrp H
          (trivialCoherentAction (yonedaGrp.obj Tgrp) H.val))).left
        (stackFiniteLocallyFree_pullback
          (trivialActionQuotientProjection Tgrp H ddesc hdesc).left (B j))).carrier)) :
    (equivariantChowEval (trivialEquivariantDMStack H hH 1) (v - (i : ℤ)) hZ
        ⟨pair.codim, hcc, pair.pair, pair.classifying, pair.classifies⟩).symm
        (rationalChowReindex (show v + (pair.pair.dimension : ℤ) - 1 - (i : ℤ) =
            (v - (i : ℤ)) + (pair.pair.dimension : ℤ) - 1 by ring)
          ((Classical.choose (equivariantChernOperations_compatible (K := ℂ)) _ hM
              (stackFiniteLocallyFree_pullback
                (pair.toQuotient (stackActionQuotientForget Tgrp H
                  (trivialCoherentAction (yonedaGrp.obj Tgrp) H.val))).left
                (stackFiniteLocallyFree_pullback
                  (trivialActionQuotientProjection Tgrp H ddesc hdesc).left (B j))) i
              (v + (pair.pair.dimension : ℤ) - 1))
            (equivariantChowEval (trivialEquivariantDMStack H hH 1) v hZ pair
              (trivialEquivariantChowLift 1 H hH hdesc' v a)))) =
      trivialEquivariantChowLift 1 H hH hdesc' (v - (i : ℤ))
        (Classical.choose (equivariantChernOperations_compatible (K := ℂ))
          (Base(H)) hH (B j) i v a) := by
  let Fc := trivialEquivariantDMStack H hH 1
  let b' : EdidinGrahamStablePair (K := ℂ) 1 (v - (i : ℤ)) (Base(H)).chowDimension :=
    ⟨pair.codim, hcc, pair.pair, pair.classifying, pair.classifies⟩
  have hspec := Classical.choose_spec (equivariantChernOperations_compatible (K := ℂ))
  let pMixed := trivialActionMixedProjection 1 H hdesc' pair
  let ℱ := stackFiniteLocallyFree_pullback
    (pair.toQuotient (stackActionQuotientForget Tgrp H
      (trivialCoherentAction (yonedaGrp.obj Tgrp) H.val))).left
    (stackFiniteLocallyFree_pullback
      (trivialActionQuotientProjection Tgrp H ddesc hdesc).left (B j))
  have hCeq : (Classical.choose (equivariantChernOperations_compatible (K := ℂ))) _ hM ℱ i
      (v + (pair.pair.dimension : ℤ) - 1) =
    (Classical.choose (equivariantChernOperations_compatible (K := ℂ))) _ hM
      (stackFiniteLocallyFree_pullback pMixed.left (B j)) i
      (v + (pair.pair.dimension : ℤ) - 1) :=
    hspec.2.2.2.2 _ hM ℱ (stackFiniteLocallyFree_pullback pMixed.left (B j)) i
      (v + (pair.pair.dimension : ℤ) - 1) ⟨hiso.some.symm⟩
  have hflat := LinearMap.congr_fun (hspec.2.2.1 _ (Base(H)) hM hH (B j) i v pMixed
    (trivialActionMixedStageProjection 1 H hH hdesc' pair).2.1 (pair.pair.dimension - 1)
    (trivialActionMixedStageProjection 1 H hH hdesc' pair).2.2.1) a
  simp only [LinearMap.comp_apply] at hflat
  have hev1 := trivialEquivariantChowLift_eval_flat 1 H hH hdesc' v hZ pair hr1 a
  have hev2 := trivialMixedStage_eval_shift 1 H hH hdesc' v hZ pair hr1 (v - (i : ℤ)) hcc
    (Classical.choose (equivariantChernOperations_compatible (K := ℂ))
      (Base(H)) hH (B j) i v a)
  apply (equivariantChowEval Fc (v - (i : ℤ)) hZ b').injective
  show (equivariantChowEval Fc (v - (i : ℤ)) hZ b')
      ((equivariantChowEval Fc (v - (i : ℤ)) hZ b').symm
        (rationalChowReindex (show v + (pair.pair.dimension : ℤ) - 1 - (i : ℤ) =
            (v - (i : ℤ)) + (pair.pair.dimension : ℤ) - 1 by ring)
          ((Classical.choose (equivariantChernOperations_compatible (K := ℂ)) _ hM ℱ i
              (v + (pair.pair.dimension : ℤ) - 1))
            (equivariantChowEval Fc v hZ pair
              (trivialEquivariantChowLift 1 H hH hdesc' v a))))) =
    (equivariantChowEval Fc (v - (i : ℤ)) hZ b')
      (trivialEquivariantChowLift 1 H hH hdesc' (v - (i : ℤ))
        (Classical.choose (equivariantChernOperations_compatible (K := ℂ))
          (Base(H)) hH (B j) i v a))
  have hev1' : equivariantChowEval Fc v hZ pair
      (trivialEquivariantChowLift 1 H hH hdesc' v a) =
      rationalChowReindex (show v + ((pair.pair.dimension - 1 : ℕ) : ℤ) =
          v + (pair.pair.dimension : ℤ) - 1 by omega)
        (rationalChowFlatPullback (((trivialEquivariantDMStack H hH 1).comparisons v).mixedDM pair)
          hH pMixed (trivialActionMixedStageProjection 1 H hH hdesc' pair).2.1
          (pair.pair.dimension - 1) (trivialActionMixedStageProjection 1 H hH hdesc' pair).2.2.1
          v a) := hev1
  rw [LinearEquiv.apply_symm_apply, hev1', hCeq]
  have hev2' : equivariantChowEval Fc (v - (i : ℤ)) hZ b'
      (trivialEquivariantChowLift 1 H hH hdesc' (v - (i : ℤ))
        (Classical.choose (equivariantChernOperations_compatible (K := ℂ))
          (Base(H)) hH (B j) i v a)) =
      rationalChowReindex (show (v - (i : ℤ)) + ((pair.pair.dimension - 1 : ℕ) : ℤ) =
          (v - (i : ℤ)) + (b'.pair.dimension : ℤ) - 1 by
        show (v - (i : ℤ)) + ((pair.pair.dimension - 1 : ℕ) : ℤ) =
          (v - (i : ℤ)) + (pair.pair.dimension : ℤ) - 1; omega)
        (rationalChowFlatPullback (((trivialEquivariantDMStack H hH 1).comparisons v).mixedDM pair)
          hH pMixed (trivialActionMixedStageProjection 1 H hH hdesc' pair).2.1
          (pair.pair.dimension - 1) (trivialActionMixedStageProjection 1 H hH hdesc' pair).2.2.1
          (v - (i : ℤ))
          (Classical.choose (equivariantChernOperations_compatible (K := ℂ))
            (Base(H)) hH (B j) i v a)) := hev2
  refine Eq.trans ?_ hev2'.symm
  erw [ordinaryChernFamily_reindex hM (stackFiniteLocallyFree_pullback pMixed.left (B j)) i,
    ← hflat, rationalChowReindex_trans, rationalChowReindex_trans]
  rfl

/-- Pulling back along a composite with an identity-isomorphic map does not
change the carrier, up to isomorphism. -/
theorem pullback_carrier_vcomp_id_iso {M Q : StackInGroupoids.{0}}
    {toQ : M.toSchPseudofunctor ⟶ Q.toSchPseudofunctor}
    {qg : Q.toSchPseudofunctor ⟶ Q.toSchPseudofunctor}
    (σ : @Iso _ Pseudofunctor.StrongTrans.homCategory qg (𝟙 _))
    (W : StackFiniteLocallyFreeModule Q) :
    Nonempty ((stackFiniteLocallyFree_pullback (toQ.vcomp qg) W).carrier ≅
      (stackFiniteLocallyFree_pullback toQ W).carrier) := by
  obtain ⟨e2⟩ := pullback_carrier_iso_of_whisker (q := toQ) σ W
  have hρ : @Iso _ Pseudofunctor.StrongTrans.homCategory (toQ ≫ 𝟙 _) toQ :=
    Bicategory.rightUnitor _
  obtain ⟨e3⟩ := pullback_carrier_iso_of_modification hρ W
  exact ⟨e2.symm.trans e3.symm⟩

/-- Capping the normalized lift of an ordinary class by an equivariant Chern
class of a bundle pulled back from the underlying stack gives the normalized
lift of the ordinary Chern operation of that bundle. -/
theorem bigJFixed_euler_cap_lift (F : SmoothProjectiveComplexVariety) {Wt : Finset ℤ}
    (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (H : FppfSliceStack S) (hH : IsSeparatedDMFiniteType (Base(H)))
    (ddesc : _) (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) H H
      (trivialCoherentAction (yonedaGrp.obj Tgrp) H.val) (𝟙 _) ddesc)
    (B : Wt → StackFiniteLocallyFreeModule (Base(H)).X)
    (j : Wt) (i : ℕ) (desc : _) (hdesc' : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) H H
      (trivialCoherentAction (yonedaGrp.obj Tgrp) H.val) (𝟙 _) desc)
    (v : ℤ) (a : rationalChowGroup (Base(H)).X v) :
    localizedEquivariantChowCap (trivialEquivariantDMStack H hH 1)
        (equivariantChowHomogeneousOperation (trivialEquivariantDMStack H hH 1) (i : ℤ)
          (equivariantChowChernClass (trivialEquivariantDMStack H hH 1)
            (stackFiniteLocallyFree_pullback
              (trivialActionQuotientProjection Tgrp H ddesc hdesc).left (B j)) i))
        (localizedHomogeneousChowClass (trivialEquivariantDMStack H hH 1) v
          (trivialEquivariantChowLift 1 H hH hdesc' v a)) =
      localizedHomogeneousChowClass (trivialEquivariantDMStack H hH 1) (v - (i : ℤ))
        (trivialEquivariantChowLift 1 H hH hdesc' (v - (i : ℤ))
          (Classical.choose (equivariantChernOperations_compatible (K := ℂ))
            (Base(H)) hH (B j) i v a)) := by
  by_cases hZ : Nonempty (GeometricPoint (Base(H)).X)
  · let Fc := trivialEquivariantDMStack H hH 1
    let Wj := stackFiniteLocallyFree_pullback
      (trivialActionQuotientProjection Tgrp H ddesc hdesc).left (B j)
    let ddim := (Base(H)).chowDimension
    let cc := (ddim - (v - (i : ℤ)) + 1).toNat
    have hcc : ddim - (v - (i : ℤ)) < (cc : ℤ) := by
      show ddim - (v - (i : ℤ)) < (((ddim - (v - (i : ℤ)) + 1).toNat : ℤ))
      omega
    have hc2 : ddim - v < (cc : ℤ) := by omega
    let pair := mkStandardStablePair (k := ℂ) (r := 1) v ddim cc hc2
    have hdim : pair.pair.dimension = max cc 1 := by
      have h := mkStandardStablePair_dimension (k := ℂ) (r := 1) v ddim cc hc2
      simpa using h
    have hr1 : 1 ≤ pair.pair.dimension := by rw [hdim]; omega
    let b' : EdidinGrahamStablePair (K := ℂ) 1 (v - (i : ℤ)) ddim :=
      ⟨pair.codim, hcc, pair.pair, pair.classifying, pair.classifies⟩
    have hM : IsSeparatedDMFiniteType
        (pair.mixed (stackActionQuotientForget Tgrp H
          (trivialCoherentAction (yonedaGrp.obj Tgrp) H.val))) :=
      (Fc.comparisons v).mixedDM pair
    have hiso := bigJFixed_euler_cap_lift_carrier_iso (H := H) (hH := hH)
      (ddesc := ddesc) (hdesc := hdesc) (B := B) (j := j) (desc := desc)
      (hdesc' := hdesc') (pair := pair)
    have hgroup := bigJFixed_euler_cap_lift_eval (H := H) (hH := hH)
      (ddesc := ddesc) (hdesc := hdesc) (B := B) (j := j) (i := i) (desc := desc)
      (hdesc' := hdesc') (v := v) (a := a) (hZ := hZ) (pair := pair) hr1 hcc hM hiso
    have hcOp : equivariantChowHomogeneousOperation Fc (i : ℤ)
          (equivariantChowChernClass Fc Wj i) =
        ⟨(equivariantChowChernClass Fc Wj i).val,
          equivariantOperationalChowClass_mem_ring Fc (i : ℤ)
            (equivariantChowChernClass Fc Wj i)⟩ :=
      Subtype.ext (equivariantChowHomogeneousOperation_coe Fc (i : ℤ)
        (equivariantChowChernClass Fc Wj i))
    have hcap : equivariantOpCap Fc
          ⟨(equivariantChowChernClass Fc Wj i).val,
            equivariantOperationalChowClass_mem_ring Fc (i : ℤ)
              (equivariantChowChernClass Fc Wj i)⟩
          (inc[Fc, v] (trivialEquivariantChowLift 1 H hH hdesc' v a)) =
        (equivariantChowChernClass Fc Wj i).val
          (EquivariantChowTest.mk Fc (𝟙 Fc.action.action))
          (inc[Fc, v] (trivialEquivariantChowLift 1 H hH hdesc' v a)) := rfl
    have hEval := Classical.choose_spec (equivariantChowChernClass_exists Fc Wj i)
      (EquivariantChowTest.mk Fc (𝟙 Fc.action.action)) v hZ pair hcc
      (trivialEquivariantChowLift 1 H hH hdesc' v a)
    dsimp only at hEval
    obtain ⟨σqg⟩ := stackActionQuotientMap_id_iso (G := Tgrp) (X := H) (A := Fc.action)
    have carrierIso := pullback_carrier_vcomp_id_iso
      (toQ := (pair.toQuotient (stackActionQuotientForget Tgrp Fc.stack Fc.action)).left) σqg Wj
    have hCeqF : (Classical.choose (equivariantChernOperations_compatible (K := ℂ))) _
        ((Fc.comparisons v).mixedDM pair)
        (stackFiniteLocallyFree_pullback
          (Pseudofunctor.StrongTrans.vcomp
            (pair.toQuotient (stackActionQuotientForget Tgrp Fc.stack Fc.action)).left
            (stackActionQuotientMap Tgrp Fc.stack Fc.stack Fc.action Fc.action
              (𝟙 Fc.action.action)).left) Wj) i (v + (pair.pair.dimension : ℤ) - ((1 : ℕ) : ℤ)) =
      (Classical.choose (equivariantChernOperations_compatible (K := ℂ))) _ hM
        (stackFiniteLocallyFree_pullback
          (pair.toQuotient (stackActionQuotientForget Tgrp H
            (trivialCoherentAction (yonedaGrp.obj Tgrp) H.val))).left Wj) i
        (v + (pair.pair.dimension : ℤ) - ((1 : ℕ) : ℤ)) :=
      (Classical.choose_spec (equivariantChernOperations_compatible (K := ℂ))).2.2.2.2 _ _
        (stackFiniteLocallyFree_pullback
          (Pseudofunctor.StrongTrans.vcomp
            (pair.toQuotient (stackActionQuotientForget Tgrp Fc.stack Fc.action)).left
            (stackActionQuotientMap Tgrp Fc.stack Fc.stack Fc.action Fc.action
              (𝟙 Fc.action.action)).left) Wj)
        (stackFiniteLocallyFree_pullback
          (pair.toQuotient (stackActionQuotientForget Tgrp H
            (trivialCoherentAction (yonedaGrp.obj Tgrp) H.val))).left Wj) i
        (v + (pair.pair.dimension : ℤ) - ((1 : ℕ) : ℤ)) ⟨carrierIso.some⟩
    exact (congrArg _ (localizedHomogeneousChowClass_eq _ _ _)).trans
      ((localizedEquivariantChowCap_tmul (trivialEquivariantDMStack H hH 1)
      (equivariantChowHomogeneousOperation (trivialEquivariantDMStack H hH 1) (i : ℤ)
        (equivariantChowChernClass (trivialEquivariantDMStack H hH 1) Wj i)) 1
      (DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup (trivialEquivariantDMStack H hH 1) v) v
        (trivialEquivariantChowLift 1 H hH hdesc' v a))).trans (by
      show LocalizedEquivariantChow.tmul Fc 1
          (equivariantOpCap Fc (equivariantChowHomogeneousOperation Fc (i : ℤ)
            (equivariantChowChernClass Fc Wj i))
            (inc[Fc, v] (trivialEquivariantChowLift 1 H hH hdesc' v a))) =
        localizedHomogeneousChowClass (trivialEquivariantDMStack H hH 1) (v - (i : ℤ))
          (trivialEquivariantChowLift 1 H hH hdesc' (v - (i : ℤ))
            (Classical.choose (equivariantChernOperations_compatible (K := ℂ))
              (Base(H)) hH (B j) i v a))
      rw [hcOp, hcap, equivariantChowChernClass_eq_choose Fc Wj i, hEval]
      exact (congrArg (fun y => LocalizedEquivariantChow.tmul Fc 1
        (DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Fc v) (v - (i : ℤ))
          ((equivariantChowEval Fc (v - (i : ℤ)) hZ b').symm
            (rationalChowReindex (show v + (pair.pair.dimension : ℤ) - 1 - (i : ℤ) =
                (v - (i : ℤ)) + (pair.pair.dimension : ℤ) - 1 by ring) y))))
        (LinearMap.congr_fun hCeqF _)).trans
        ((congrArg (fun y => LocalizedEquivariantChow.tmul Fc 1
          (DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Fc v) (v - (i : ℤ)) y)) hgroup).trans
          (localizedHomogeneousChowClass_eq _ _ _).symm))
)
  · have h1 : trivialEquivariantChowLift 1 H hH hdesc' v a = 0 :=
      (equivariantChowGroup_subsingleton (trivialEquivariantDMStack H hH 1) v hZ).elim _ 0
    have h2 : trivialEquivariantChowLift 1 H hH hdesc' (v - (i : ℤ))
        (Classical.choose (equivariantChernOperations_compatible (K := ℂ))
          (Base(H)) hH (B j) i v a) = 0 :=
      (equivariantChowGroup_subsingleton (trivialEquivariantDMStack H hH 1) (v - (i : ℤ)) hZ).elim _ 0
    have h0v : localizedHomogeneousChowClass (trivialEquivariantDMStack H hH 1) v
        (trivialEquivariantChowLift 1 H hH hdesc' v a) = 0 := by
      rw [h1]
      exact (localizedHomogeneousChowClass_eq _ _ _).trans
        ((congrArg (LocalizedEquivariantChow.tmul (trivialEquivariantDMStack H hH 1) 1) (map_zero _)).trans (by exact LocalizedEquivariantChow.tmul_zero _ _))
    have h0v' : localizedHomogeneousChowClass (trivialEquivariantDMStack H hH 1) (v - (i : ℤ))
        (trivialEquivariantChowLift 1 H hH hdesc' (v - (i : ℤ))
          (Classical.choose (equivariantChernOperations_compatible (K := ℂ))
            (Base(H)) hH (B j) i v a)) = 0 := by
      rw [h2]
      exact (localizedHomogeneousChowClass_eq _ _ _).trans
        ((congrArg (LocalizedEquivariantChow.tmul (trivialEquivariantDMStack H hH 1) 1) (map_zero _)).trans (by exact LocalizedEquivariantChow.tmul_zero _ _))
    rw [h0v, h0v', map_zero]

end HodgeAtoms.Stack
