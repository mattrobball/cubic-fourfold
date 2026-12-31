module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.class

import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.transport
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.carrier
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_flat_pullback
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_flat_pullback_public.equivariantChowFlatPullback.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.equivariantChow_mixedFunctoriality
import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772.api

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "inc[" Z ", " i "]" => DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Z v) i

/-- Ordinary Chern operations commute with flat pullback, for a bundle upstairs which is the
pullback up to isomorphism, with degrees renamed. -/
private theorem ordinaryChern_flat_reindex {U Y : StackOver (Spec (CommRingCat.of k))}
    (hU : IsSeparatedDMFiniteType U) (hY : IsSeparatedDMFiniteType Y) (p : StackOver.Hom U Y)
    (hp : IsFlatMorphismDMStacks p.left) (d : ℕ)
    (hd : IsPureRelativeDimensionDMStacks p.left d) (F : StackFiniteLocallyFreeModule Y.X)
    (G : StackFiniteLocallyFreeModule U.X)
    (hG : Nonempty (G.carrier ≅ (stackFiniteLocallyFree_pullback p.left F).carrier))
    (j : ℕ) (m n m' n' : ℤ) (e0 : m - (j : ℤ) = n) (e1 : m + (d : ℤ) = m')
    (e2 : m' - (j : ℤ) = n') (e3 : n' = n + (d : ℤ)) (t : rationalChowGroup Y.X m) :
    rationalChowFlatPullback hU hY p hp d hd n
        (rationalChowReindex e0
          ((Classical.choose (equivariantChernOperations_compatible (K := k))) Y hY F j m t)) =
      rationalChowReindex e3
        (rationalChowReindex e2
          ((Classical.choose (equivariantChernOperations_compatible (K := k))) U hU G j m'
            (rationalChowReindex e1 (rationalChowFlatPullback hU hY p hp d hd m t)))) := by
  subst e0 e1 e2
  have h := (Classical.choose_spec (equivariantChernOperations_compatible (K := k)))
  rw [rationalChowReindex_self, rationalChowReindex_self, rationalChowReindex_self,
    h.2.2.2.2 U hU G _ j _ hG]
  exact (LinearMap.congr_fun (h.2.2.1 U Y hU hY F j m p hp d hd) t).symm

/-- The stage Chern operations commute with equivariant flat pullback, evaluated at one stable
pair. -/
private theorem eval_stageChern_flatPullback (X : AffineEquivariantDMStack k r)
    (E : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp X.stack X.action).X) (j : ℕ)
    (Z' Z : AffineEquivariantDMStack k r) (h : Z'.action.action ⟶ Z.action.action)
    (hf : IsFlatMorphismDMStacks
      (coherentActionUnderlyingMap Tgrp Z'.stack Z'.action Z.stack Z.action h).left)
    (d : ℕ) (hd : IsPureRelativeDimensionDMStacks
      (coherentActionUnderlyingMap Tgrp Z'.stack Z'.action Z.stack Z.action h).left d)
    (g : Z.action.action ⟶ X.action.action) (i : ℤ)
    (hZ' : Nonempty (GeometricPoint Z'.toStackOver.X))
    (hZ : Nonempty (GeometricPoint Z.toStackOver.X))
    (b : EdidinGrahamStablePair (K := k) r i Z.toStackOver.chowDimension)
    (hb : Z.toStackOver.chowDimension - (i - (j : ℤ)) < (b.codim : ℤ))
    (stable : Z'.toStackOver.chowDimension - (i + (d : ℤ)) < (b.codim : ℤ))
    (stable' : Z'.toStackOver.chowDimension - (i - (j : ℤ) + (d : ℤ)) < (b.codim : ℤ))
    (hb' : Z'.toStackOver.chowDimension - (i + (d : ℤ) - (j : ℤ)) < (b.codim : ℤ))
    (x : EquivariantChowGroup Z i) :
    equivariantChowEval Z' (i - (j : ℤ) + (d : ℤ)) hZ'
        ⟨b.codim, stable', b.pair, b.classifying, b.classifies⟩
        (equivariantChowFlatPullback Z' Z h hf d hd (i - (j : ℤ))
          (stageChern (Classical.choose (equivariantChernOperations_compatible (K := k)))
            Z (stackFiniteLocallyFree_pullback
              (stackActionQuotientMap Tgrp Z.stack X.stack Z.action X.action g).left E)
            j i hZ b hb x)) =
      rationalChowReindex
        (show i + (d : ℤ) - (j : ℤ) + (b.pair.dimension : ℤ) - (r : ℤ) =
          i - (j : ℤ) + (d : ℤ) + (b.pair.dimension : ℤ) - (r : ℤ) by omega)
        (equivariantChowEval Z' (i + (d : ℤ) - (j : ℤ)) hZ'
          ⟨b.codim, hb', b.pair, b.classifying, b.classifies⟩
          (stageChern (Classical.choose (equivariantChernOperations_compatible (K := k)))
            Z' (stackFiniteLocallyFree_pullback
              (stackActionQuotientMap Tgrp Z'.stack X.stack Z'.action X.action (h ≫ g)).left E)
            j (i + (d : ℤ)) hZ' ⟨b.codim, stable, b.pair, b.classifying, b.classifies⟩ hb'
            (equivariantChowFlatPullback Z' Z h hf d hd i x))) := by
  obtain ⟨hMX, hMY, -, -, hflat, -⟩ :=
    equivariantChow_mixedFunctoriality b.pair b.classifying b.classifies
      Z'.stack Z.stack Z'.action Z.action Z'.isDM Z.isDM h
  obtain ⟨hflatm, hpdimm⟩ := hflat d hf hd
  rw [equivariantChowFlatPullback_atAnyStablePair Z' Z h hf d hd (i - (j : ℤ)) hZ hZ'
      ⟨b.codim, hb, b.pair, b.classifying, b.classifies⟩ stable',
    equivariantChowFlatPullbackAtStablePair_eval Z' Z h hf d hd (i - (j : ℤ)) hZ hZ'
      ⟨b.codim, hb, b.pair, b.classifying, b.classifies⟩ stable' hMX hMY hflatm hpdimm,
    eval_stageChern Z _ j i hZ b hb, eval_stageChern Z' _ j (i + (d : ℤ)) hZ'
      ⟨b.codim, stable, b.pair, b.classifying, b.classifies⟩ hb',
    equivariantChowFlatPullback_atAnyStablePair Z' Z h hf d hd i hZ hZ' b stable,
    equivariantChowFlatPullbackAtStablePair_eval Z' Z h hf d hd i hZ hZ' b stable
      hMX hMY hflatm hpdimm]
  have key := ordinaryChern_flat_reindex hMX hMY _ hflatm d hpdimm _ _
    (mixedBundle_carrier_iso X E Z' Z h g b) j
    (i + (b.pair.dimension : ℤ) - (r : ℤ)) (i - (j : ℤ) + (b.pair.dimension : ℤ) - (r : ℤ))
    (i + (d : ℤ) + (b.pair.dimension : ℤ) - (r : ℤ))
    (i + (d : ℤ) - (j : ℤ) + (b.pair.dimension : ℤ) - (r : ℤ))
    (by omega) (by omega) (by omega) (by omega) (equivariantChowEval Z i hZ b x)
  refine (congrArg _ key).trans ?_
  refine (rationalChowReindex_trans_apply _ _ _).trans ?_
  refine (rationalChowReindex_trans_apply _ _ _).trans ?_
  refine Eq.trans ?_ (rationalChowReindex_trans_apply _ _ _).symm
  rfl

/-- The Chern family commutes with equivariant flat pullback. -/
theorem chernFamily_flat (X : AffineEquivariantDMStack k r)
    (E : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp X.stack X.action).X) (j : ℕ)
    (Z' Z : AffineEquivariantDMStack k r) (h : Z'.action.action ⟶ Z.action.action)
    (hf : IsFlatMorphismDMStacks
      (coherentActionUnderlyingMap Tgrp Z'.stack Z'.action Z.stack Z.action h).left)
    (d : ℕ) (hd : IsPureRelativeDimensionDMStacks
      (coherentActionUnderlyingMap Tgrp Z'.stack Z'.action Z.stack Z.action h).left d)
    (g : Z.action.action ⟶ X.action.action) :
    (chernFamily X E j (EquivariantChowTest.mk Z' (h ≫ g))).comp
        (equivariantChowTotalFlat (k := k) (r := r) Z' Z h hf d hd) =
      (equivariantChowTotalFlat (k := k) (r := r) Z' Z h hf d hd).comp
        (chernFamily X E j (EquivariantChowTest.mk Z g)) := by
  refine DirectSum.linearMap_ext ℚ fun i => LinearMap.ext fun x => ?_
  by_cases hZ' : Nonempty (GeometricPoint Z'.toStackOver.X)
  swap
  · have h0 : ∀ m (y : EquivariantChowGroup Z' m), inc[Z', m] y = 0 := fun m y => by
      have := equivariantChowGroup_subsingleton Z' m hZ'
      rw [Subsingleton.elim y 0, map_zero]
    have htot : ∀ y, equivariantChowTotalFlat (k := k) (r := r) Z' Z h hf d hd y = 0 := by
      intro y
      have hz : equivariantChowTotalFlat (k := k) (r := r) Z' Z h hf d hd = 0 := by
        refine DirectSum.linearMap_ext ℚ fun m => LinearMap.ext fun z => ?_
        change equivariantChowTotalFlat (k := k) (r := r) Z' Z h hf d hd (inc[Z, m] z) = 0
        rw [equivariantChowTotalFlat_lof]
        exact h0 _ _
      rw [hz]
      rfl
    change chernFamily X E j (EquivariantChowTest.mk Z' (h ≫ g))
        (equivariantChowTotalFlat (k := k) (r := r) Z' Z h hf d hd (inc[Z, i] x)) =
      equivariantChowTotalFlat (k := k) (r := r) Z' Z h hf d hd
        (chernFamily X E j (EquivariantChowTest.mk Z g) (inc[Z, i] x))
    exact (congrArg _ (htot (inc[Z, i] x))).trans ((map_zero _).trans (htot _).symm)
  have hZ : Nonempty (GeometricPoint Z.toStackOver.X) :=
    nonempty_geometricPoint_of_hom
      (coherentActionUnderlyingMap Tgrp Z'.stack Z'.action Z.stack Z.action h).left hZ'
  change chernFamily X E j (EquivariantChowTest.mk Z' (h ≫ g))
      (equivariantChowTotalFlat (k := k) (r := r) Z' Z h hf d hd (inc[Z, i] x)) =
    equivariantChowTotalFlat (k := k) (r := r) Z' Z h hf d hd
      (chernFamily X E j (EquivariantChowTest.mk Z g) (inc[Z, i] x))
  obtain ⟨b, hc⟩ := exists_stablePair_codim_gt (k := k) (r := r) i
    Z.toStackOver.chowDimension (max (Z.toStackOver.chowDimension - (i - (j : ℤ)))
      (Z'.toStackOver.chowDimension - (i - (j : ℤ))))
  have hb : Z.toStackOver.chowDimension - (i - (j : ℤ)) < (b.codim : ℤ) := by omega
  have stable : Z'.toStackOver.chowDimension - (i + (d : ℤ)) < (b.codim : ℤ) := by omega
  have stable' : Z'.toStackOver.chowDimension - (i - (j : ℤ) + (d : ℤ)) < (b.codim : ℤ) := by
    omega
  have hb' : Z'.toStackOver.chowDimension - (i + (d : ℤ) - (j : ℤ)) < (b.codim : ℤ) := by omega
  erw [equivariantChowTotalFlat_lof,
    chernFamily_apply_lof X E j (EquivariantChowTest.mk Z' (h ≫ g)) (i + (d : ℤ)) hZ'
      ⟨b.codim, stable, b.pair, b.classifying, b.classifies⟩ hb',
    chernFamily_apply_lof X E j (EquivariantChowTest.mk Z g) i hZ b hb,
    equivariantChowTotalFlat_lof]
  exact lof_eq_lof_of_eval Z' hZ'
    (show i + (d : ℤ) - (j : ℤ) = i - (j : ℤ) + (d : ℤ) by omega)
    ⟨b.codim, hb', b.pair, b.classifying, b.classifies⟩ stable' _ _
    (eval_stageChern_flatPullback X E j Z' Z h hf d hd g i hZ' hZ b hb stable stable' hb' x)

end HodgeAtoms.Stack
