module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.class

import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.transport
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_refined_gysin
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_refined_gysin_public.equivariantChowRefinedGysin.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.equivariantChow_mixedFunctoriality
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap.api
import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772.api

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "inc[" Z ", " i "]" => DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Z v) i

/-- Proper pushforward commutes with reindexing of degrees. -/
private theorem chowProperPushforward_reindex {X Y : StackOver (Spec (CommRingCat.of k))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y) (f : StackOver.Hom X Y)
    (hf : IsProperMorphismDMStacks hX hY f) {m n : ℤ} (e : m = n) (x : rationalChowGroup X.X m) :
    chowProperPushforward k n hX hY f hf (rationalChowReindex e x) =
      rationalChowReindex e (chowProperPushforward k m hX hY f hf x) := by
  subst e
  rw [rationalChowReindex_self, rationalChowReindex_self]

/-- Ordinary Chern operations commute with refined Gysin followed by proper pushforward, for a
bundle upstairs which is the pullback up to isomorphism, with degrees renamed. -/
private theorem ordinaryChern_gysin_reindex {Y' Y Z U : StackOver (Spec (CommRingCat.of k))}
    (hY' : IsSeparatedDMFiniteType Y') (hY : IsSeparatedDMFiniteType Y)
    (hZ : IsSeparatedDMFiniteType Z) (hU : IsSeparatedDMFiniteType U)
    (i : StackOver.Hom Y' Y) (g : StackOver.Hom Z Y) (d : ℕ)
    (hi : IsStackRegularClosedImmersionOfCodimension d i.left)
    (hP : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i))
    (e : StackOver.Hom (StackOver.twoFibreProduct g i) U)
    (he : IsProperMorphismDMStacks hP hU e) (F : StackFiniteLocallyFreeModule Z.X)
    (G : StackFiniteLocallyFreeModule U.X)
    (hG : Nonempty ((stackFiniteLocallyFree_pullback e.left G).carrier ≅
      (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductFst g i).left F).carrier))
    (j : ℕ) (m n m' n' : ℤ) (e0 : m - (j : ℤ) = n) (e1 : m - (d : ℤ) = m')
    (e2 : m' - (j : ℤ) = n') (e3 : n' = n - (d : ℤ)) (t : rationalChowGroup Z.X m) :
    chowProperPushforward k (n - (d : ℤ)) hP hU e he
        (refinedGysin hY' hY hZ i g d hi n
          (rationalChowReindex e0
            ((Classical.choose (equivariantChernOperations_compatible (K := k))) Z hZ F j m t))) =
      rationalChowReindex e3
        (rationalChowReindex e2
          ((Classical.choose (equivariantChernOperations_compatible (K := k))) U hU G j m'
            (rationalChowReindex e1
              (chowProperPushforward k (m - (d : ℤ)) hP hU e he
                (refinedGysin hY' hY hZ i g d hi m t))))) := by
  subst e0 e1 e2
  have h := (Classical.choose_spec (equivariantChernOperations_compatible (K := k)))
  rw [rationalChowReindex_self, rationalChowReindex_self, rationalChowReindex_self]
  have hpush := LinearMap.congr_fun
    (h.2.1 (StackOver.twoFibreProduct g i) U hP hU G j (m - (d : ℤ)) e he)
    (refinedGysin hY' hY hZ i g d hi m t)
  have hgys := LinearMap.congr_fun
    (h.2.2.2.1 Y' Y Z hY' hY hZ i g d hi hP F j m) t
  have hiso := h.2.2.2.2 (StackOver.twoFibreProduct g i) hP
    (stackFiniteLocallyFree_pullback e.left G) _ j (m - (d : ℤ)) hG
  rw [hiso] at hpush
  refine (Eq.trans ?_ (congrArg (rationalChowReindex e3) hpush.symm))
  exact (congrArg _ hgys.symm).trans (chowProperPushforward_reindex hP hU e he _ _)

/-- The stage Chern operations commute with equivariant refined Gysin, evaluated at one stable
pair. -/
private theorem eval_stageChern_gysin (X : AffineEquivariantDMStack k r)
    (E : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp X.stack X.action).X) (j : ℕ)
    (Y' Y Z W : AffineEquivariantDMStack k r)
    (jY : Y'.action.action ⟶ Y.action.action) (gY : Z.action.action ⟶ Y.action.action) (d : ℕ)
    (hj : IsStackRegularClosedImmersionOfCodimension d
      (coherentActionUnderlyingMap Tgrp Y'.stack Y'.action Y.stack Y.action jY).left)
    (α : W.action.action ⟶
      coherentActionTwoFibreProduct.{_, _, u, u + 1} (yonedaGrp.obj Tgrp) gY jY)
    (hC : ∀ x, (α.app x).toFunctor.IsEquivalence)
    (g : Z.action.action ⟶ X.action.action) (i : ℤ)
    (hW : Nonempty (GeometricPoint W.toStackOver.X))
    (hZ : Nonempty (GeometricPoint Z.toStackOver.X))
    (b : EdidinGrahamStablePair (K := k) r i Z.toStackOver.chowDimension)
    (hb : Z.toStackOver.chowDimension - (i - (j : ℤ)) < (b.codim : ℤ))
    (stable : W.toStackOver.chowDimension - (i - (d : ℤ)) < (b.codim : ℤ))
    (stable' : W.toStackOver.chowDimension - (i - (j : ℤ) - (d : ℤ)) < (b.codim : ℤ))
    (hb' : W.toStackOver.chowDimension - (i - (d : ℤ) - (j : ℤ)) < (b.codim : ℤ))
    (x : EquivariantChowGroup Z i) :
    equivariantChowEval W (i - (j : ℤ) - (d : ℤ)) hW
        ⟨b.codim, stable', b.pair, b.classifying, b.classifies⟩
        (equivariantChowRefinedGysin Y' Y Z W jY gY d hj α hC (i - (j : ℤ))
          (stageChern (Classical.choose (equivariantChernOperations_compatible (K := k)))
            Z (stackFiniteLocallyFree_pullback
              (stackActionQuotientMap Tgrp Z.stack X.stack Z.action X.action g).left E)
            j i hZ b hb x)) =
      rationalChowReindex
        (show i - (d : ℤ) - (j : ℤ) + (b.pair.dimension : ℤ) - (r : ℤ) =
          i - (j : ℤ) - (d : ℤ) + (b.pair.dimension : ℤ) - (r : ℤ) by omega)
        (equivariantChowEval W (i - (d : ℤ) - (j : ℤ)) hW
          ⟨b.codim, hb', b.pair, b.classifying, b.classifies⟩
          (stageChern (Classical.choose (equivariantChernOperations_compatible (K := k)))
            W (stackFiniteLocallyFree_pullback
              (stackActionQuotientMap Tgrp W.stack X.stack W.action X.action
                (coherentActionFibreProjection (yonedaGrp.obj Tgrp) gY jY α ≫ g)).left E)
            j (i - (d : ℤ)) hW ⟨b.codim, stable, b.pair, b.classifying, b.classifies⟩ hb'
            (equivariantChowRefinedGysin Y' Y Z W jY gY d hj α hC i x))) := by
  rw [equivariantChowRefinedGysin_atAnyStablePair Y' Y Z W jY gY d hj α hC (i - (j : ℤ)) hZ hW
      ⟨b.codim, hb, b.pair, b.classifying, b.classifies⟩ stable',
    equivariantChowRefinedGysinAtStablePair_eval Y' Y Z W jY gY d hj α hC (i - (j : ℤ)) hZ hW
      ⟨b.codim, hb, b.pair, b.classifying, b.classifies⟩ stable',
    eval_stageChern Z _ j i hZ b hb, eval_stageChern W _ j (i - (d : ℤ)) hW
      ⟨b.codim, stable, b.pair, b.classifying, b.classifies⟩ hb',
    equivariantChowRefinedGysin_atAnyStablePair Y' Y Z W jY gY d hj α hC i hZ hW b stable,
    equivariantChowRefinedGysinAtStablePair_eval Y' Y Z W jY gY d hj α hC i hZ hW b stable]
  obtain ⟨hY', hY, hMZ, hReg, hP, hMW, e, he, hw, hgys⟩ :=
    equivariantChowMixedRefinedGysin_eq Y' Y Z W jY gY d hj α hC i b
  have hgys' : ∀ degree : ℤ,
      equivariantChowMixedRefinedGysin Y' Y Z W jY gY d hj α hC (i - (j : ℤ))
        ⟨b.codim, hb, b.pair, b.classifying, b.classifies⟩ degree =
      equivariantChowMixedRefinedGysin Y' Y Z W jY gY d hj α hC i b degree := fun _ =>
    equivariantChowMixedRefinedGysin_congr Y' Y Z W jY gY d hj α hC _ _ _ _ _
  rw [hgys', hgys, hgys]
  obtain ⟨-, -, hcart, -⟩ :=
    equivariantChow_mixedFunctoriality b.pair b.classifying b.classifies
      W.stack Z.stack W.action Z.action W.isDM Z.isDM
      (coherentActionFibreProjection (yonedaGrp.obj Tgrp) gY jY α)
  have hcarrier : Nonempty ((stackFiniteLocallyFree_pullback e.left
        (stackFiniteLocallyFree_pullback
          (b.toQuotient (stackActionQuotientForget Tgrp W.stack W.action)).left
          (stackFiniteLocallyFree_pullback
            (stackActionQuotientMap Tgrp W.stack X.stack W.action X.action
              (coherentActionFibreProjection (yonedaGrp.obj Tgrp) gY jY α ≫ g)).left E))).carrier ≅
      (stackFiniteLocallyFree_pullback
        (StackOver.twoFibreProductFst
          (equivariantChowMixedGysinMaps Y' Y Z W jY gY α b).2.1
          (equivariantChowMixedGysinMaps Y' Y Z W jY gY α b).1).left
        (stackFiniteLocallyFree_pullback
          (b.toQuotient (stackActionQuotientForget Tgrp Z.stack Z.action)).left
          (stackFiniteLocallyFree_pullback
            (stackActionQuotientMap Tgrp Z.stack X.stack Z.action X.action g).left E))).carrier) := by
    rw [EdidinGrahamStablePair.toQuotient_def, EdidinGrahamStablePair.toQuotient_def]
    rw [equivariantChowMixedGysinMaps_snd_snd] at hw
    exact pullback_three_carrier_iso _ _ _ _ _ _
      (nonempty_gysin_paste_iso_vcomp e.left _ _ _ _ _ _ _ hcart.twoCell
        (stackActionQuotientMap_comp Tgrp W.stack Z.stack X.stack W.action Z.action X.action
          (coherentActionFibreProjection (yonedaGrp.obj Tgrp) gY jY α) g) hw).some E
  have key := ordinaryChern_gysin_reindex hY' hY hMZ hMW _ _ d hReg hP e he _ _ hcarrier j
    (i + (b.pair.dimension : ℤ) - (r : ℤ)) (i - (j : ℤ) + (b.pair.dimension : ℤ) - (r : ℤ))
    (i - (d : ℤ) + (b.pair.dimension : ℤ) - (r : ℤ))
    (i - (d : ℤ) - (j : ℤ) + (b.pair.dimension : ℤ) - (r : ℤ))
    (by omega) (by omega) (by omega) (by omega) (equivariantChowEval Z i hZ b x)
  refine (congrArg _ key).trans ?_
  refine (rationalChowReindex_trans_apply _ _ _).trans ?_
  refine (rationalChowReindex_trans_apply _ _ _).trans ?_
  refine Eq.trans ?_ (rationalChowReindex_trans_apply _ _ _).symm
  rfl

/-- The Chern family commutes with equivariant refined Gysin. -/
theorem chernFamily_gysin (X : AffineEquivariantDMStack k r)
    (E : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp X.stack X.action).X) (j : ℕ)
    (Y' Y Z W : AffineEquivariantDMStack k r)
    (jY : Y'.action.action ⟶ Y.action.action) (gY : Z.action.action ⟶ Y.action.action) (d : ℕ)
    (hj : IsStackRegularClosedImmersionOfCodimension d
      (coherentActionUnderlyingMap Tgrp Y'.stack Y'.action Y.stack Y.action jY).left)
    (α : W.action.action ⟶
      coherentActionTwoFibreProduct.{_, _, u, u + 1} (yonedaGrp.obj Tgrp) gY jY)
    (hC : ∀ x, (α.app x).toFunctor.IsEquivalence)
    (g : Z.action.action ⟶ X.action.action) :
    (chernFamily X E j (EquivariantChowTest.mk W
          (coherentActionFibreProjection (yonedaGrp.obj Tgrp) gY jY α ≫ g))).comp
        (equivariantChowTotalGysin (k := k) (r := r) Y' Y Z W jY gY d hj α hC) =
      (equivariantChowTotalGysin (k := k) (r := r) Y' Y Z W jY gY d hj α hC).comp
        (chernFamily X E j (EquivariantChowTest.mk Z g)) := by
  refine DirectSum.linearMap_ext ℚ fun i => LinearMap.ext fun x => ?_
  change chernFamily X E j (EquivariantChowTest.mk W
        (coherentActionFibreProjection (yonedaGrp.obj Tgrp) gY jY α ≫ g))
      (equivariantChowTotalGysin (k := k) (r := r) Y' Y Z W jY gY d hj α hC (inc[Z, i] x)) =
    equivariantChowTotalGysin (k := k) (r := r) Y' Y Z W jY gY d hj α hC
      (chernFamily X E j (EquivariantChowTest.mk Z g) (inc[Z, i] x))
  by_cases hW : Nonempty (GeometricPoint W.toStackOver.X)
  swap
  · have h0 : ∀ m (y : EquivariantChowGroup W m), inc[W, m] y = 0 := fun m y => by
      have := equivariantChowGroup_subsingleton W m hW
      rw [Subsingleton.elim y 0, map_zero]
    have htot : ∀ y, equivariantChowTotalGysin (k := k) (r := r) Y' Y Z W jY gY d hj α hC y =
        0 := by
      intro y
      have hz : equivariantChowTotalGysin (k := k) (r := r) Y' Y Z W jY gY d hj α hC = 0 := by
        refine DirectSum.linearMap_ext ℚ fun m => LinearMap.ext fun z => ?_
        change equivariantChowTotalGysin (k := k) (r := r) Y' Y Z W jY gY d hj α hC
          (inc[Z, m] z) = 0
        rw [equivariantChowTotalGysin_lof]
        exact h0 _ _
      rw [hz]
      rfl
    exact (congrArg _ (htot (inc[Z, i] x))).trans ((map_zero _).trans (htot _).symm)
  have hZ : Nonempty (GeometricPoint Z.toStackOver.X) :=
    nonempty_geometricPoint_of_hom
      (coherentActionUnderlyingMap Tgrp W.stack W.action Z.stack Z.action
        (coherentActionFibreProjection (yonedaGrp.obj Tgrp) gY jY α)).left hW
  obtain ⟨b, hcodim⟩ := exists_stablePair_codim_gt (k := k) (r := r) i
    Z.toStackOver.chowDimension (max (Z.toStackOver.chowDimension - (i - (j : ℤ)))
      (W.toStackOver.chowDimension - (i - (d : ℤ) - (j : ℤ))))
  have hb : Z.toStackOver.chowDimension - (i - (j : ℤ)) < (b.codim : ℤ) := by omega
  have stable : W.toStackOver.chowDimension - (i - (d : ℤ)) < (b.codim : ℤ) := by omega
  have stable' : W.toStackOver.chowDimension - (i - (j : ℤ) - (d : ℤ)) < (b.codim : ℤ) := by
    omega
  have hb' : W.toStackOver.chowDimension - (i - (d : ℤ) - (j : ℤ)) < (b.codim : ℤ) := by omega
  erw [equivariantChowTotalGysin_lof,
    chernFamily_apply_lof X E j (EquivariantChowTest.mk W
      (coherentActionFibreProjection (yonedaGrp.obj Tgrp) gY jY α ≫ g)) (i - (d : ℤ)) hW
      ⟨b.codim, stable, b.pair, b.classifying, b.classifies⟩ hb',
    chernFamily_apply_lof X E j (EquivariantChowTest.mk Z g) i hZ b hb,
    equivariantChowTotalGysin_lof]
  exact lof_eq_lof_of_eval W hW
    (show i - (d : ℤ) - (j : ℤ) = i - (j : ℤ) - (d : ℤ) by omega)
    ⟨b.codim, hb', b.pair, b.classifying, b.classifies⟩ stable' _ _
    (eval_stageChern_gysin X E j Y' Y Z W jY gY d hj α hC g i hW hZ b hb stable stable' hb' x)

end HodgeAtoms.Stack
