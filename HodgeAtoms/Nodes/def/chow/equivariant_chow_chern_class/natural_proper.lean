module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.class

import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.transport
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.carrier
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward_public.equivariantChowPushforward.api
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

/-- Ordinary Chern operations commute with proper pushforward, for a bundle upstairs which
is the pullback up to isomorphism, with degrees renamed. -/
private theorem ordinaryChern_proper_reindex {U Y : StackOver (Spec (CommRingCat.of k))}
    (hU : IsSeparatedDMFiniteType U) (hY : IsSeparatedDMFiniteType Y) (p : StackOver.Hom U Y)
    (hp : IsProperMorphismDMStacks hU hY p) (F : StackFiniteLocallyFreeModule Y.X)
    (G : StackFiniteLocallyFreeModule U.X)
    (hG : Nonempty (G.carrier ≅ (stackFiniteLocallyFree_pullback p.left F).carrier))
    (j : ℕ) (m n : ℤ) (e : m - (j : ℤ) = n) (t : rationalChowGroup U.X m) :
    rationalChowReindex e
        ((Classical.choose (equivariantChernOperations_compatible (K := k))) Y hY F j m
          (chowProperPushforward k m hU hY p hp t)) =
      chowProperPushforward k n hU hY p hp
        (rationalChowReindex e
          ((Classical.choose (equivariantChernOperations_compatible (K := k))) U hU G j m t)) := by
  subst e
  have h := (Classical.choose_spec (equivariantChernOperations_compatible (K := k)))
  rw [rationalChowReindex_self, rationalChowReindex_self, h.2.2.2.2 U hU G _ j m hG]
  exact LinearMap.congr_fun (h.2.1 U Y hU hY F j m p hp) t

/-- The stage Chern operations commute with equivariant proper pushforward. -/
private theorem stageChern_pushforward (X : AffineEquivariantDMStack k r)
    (E : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp X.stack X.action).X) (j : ℕ)
    (Z' Z : AffineEquivariantDMStack k r) (h : Z'.action.action ⟶ Z.action.action)
    (hh : IsProperMorphismDMStacks Z'.isDM Z.isDM
      (coherentActionUnderlyingMap Tgrp Z'.stack Z'.action Z.stack Z.action h))
    (g : Z.action.action ⟶ X.action.action) (i : ℤ)
    (hZ' : Nonempty (GeometricPoint Z'.toStackOver.X))
    (hZ : Nonempty (GeometricPoint Z.toStackOver.X))
    (b' : EdidinGrahamStablePair (K := k) r i Z'.toStackOver.chowDimension)
    (hb' : Z'.toStackOver.chowDimension - (i - (j : ℤ)) < (b'.codim : ℤ))
    (hb : Z.toStackOver.chowDimension - (i - (j : ℤ)) < (b'.codim : ℤ))
    (stable : Z.toStackOver.chowDimension - i < (b'.codim : ℤ))
    (x : EquivariantChowGroup Z' i) :
    stageChern (Classical.choose (equivariantChernOperations_compatible (K := k)))
        Z (stackFiniteLocallyFree_pullback
          (stackActionQuotientMap Tgrp Z.stack X.stack Z.action X.action g).left E) j i hZ
        ⟨b'.codim, stable, b'.pair, b'.classifying, b'.classifies⟩ hb
        (equivariantChowPushforward Z' Z h hh i x) =
      equivariantChowPushforward Z' Z h hh (i - (j : ℤ))
        (stageChern (Classical.choose (equivariantChernOperations_compatible (K := k)))
          Z' (stackFiniteLocallyFree_pullback
          (stackActionQuotientMap Tgrp Z'.stack X.stack Z'.action X.action (h ≫ g)).left E)
          j i hZ' b' hb' x) := by
  obtain ⟨hMX, hMY, hcart, hproper, -⟩ :=
    equivariantChow_mixedFunctoriality b'.pair b'.classifying b'.classifies
      Z'.stack Z.stack Z'.action Z.action Z'.isDM Z.isDM h
  have hm := hproper hMX hMY hh
  apply (equivariantChowEval Z (i - (j : ℤ)) hZ
    ⟨b'.codim, hb, b'.pair, b'.classifying, b'.classifies⟩).injective
  refine (eval_stageChern Z _ j i hZ
    ⟨b'.codim, stable, b'.pair, b'.classifying, b'.classifies⟩ hb _).trans ?_
  rw [equivariantChowPushforward_atAnyStablePair Z' Z h hh i hZ' hZ b' stable,
    equivariantChowPushforwardAtStablePair_eval Z' Z h hh i hZ' hZ b' stable hMX hMY hm,
    equivariantChowPushforward_atAnyStablePair Z' Z h hh (i - (j : ℤ)) hZ' hZ
      ⟨b'.codim, hb', b'.pair, b'.classifying, b'.classifies⟩ hb,
    equivariantChowPushforwardAtStablePair_eval Z' Z h hh (i - (j : ℤ)) hZ' hZ
      ⟨b'.codim, hb', b'.pair, b'.classifying, b'.classifies⟩ hb hMX hMY hm,
    eval_stageChern Z' _ j i hZ' b' hb']
  exact ordinaryChern_proper_reindex hMX hMY _ hm _ _
    (mixedBundle_carrier_iso X E Z' Z h g b') j _ _ _ _

/-- The Chern family commutes with equivariant proper pushforward. -/
theorem chernFamily_proper (X : AffineEquivariantDMStack k r)
    (E : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp X.stack X.action).X) (j : ℕ)
    (Z' Z : AffineEquivariantDMStack k r) (h : Z'.action.action ⟶ Z.action.action)
    (hh : IsProperMorphismDMStacks Z'.isDM Z.isDM
      (coherentActionUnderlyingMap Tgrp Z'.stack Z'.action Z.stack Z.action h))
    (g : Z.action.action ⟶ X.action.action) :
    (chernFamily X E j (EquivariantChowTest.mk Z g)).comp
        (equivariantChowTotalMap Z' Z id (equivariantChowPushforward Z' Z h hh)) =
      (equivariantChowTotalMap Z' Z id (equivariantChowPushforward Z' Z h hh)).comp
        (chernFamily X E j (EquivariantChowTest.mk Z' (h ≫ g))) := by
  refine DirectSum.linearMap_ext ℚ fun i => LinearMap.ext fun x => ?_
  by_cases hZ' : Nonempty (GeometricPoint Z'.toStackOver.X)
  swap
  · have := equivariantChowGroup_subsingleton Z' i hZ'
    rw [Subsingleton.elim x 0, map_zero, map_zero]
  change chernFamily X E j (EquivariantChowTest.mk Z g)
      (equivariantChowTotalMap Z' Z id (equivariantChowPushforward Z' Z h hh)
        (inc[Z', i] x)) =
    equivariantChowTotalMap Z' Z id (equivariantChowPushforward Z' Z h hh)
      (chernFamily X E j (EquivariantChowTest.mk Z' (h ≫ g)) (inc[Z', i] x))
  have hZ : Nonempty (GeometricPoint Z.toStackOver.X) :=
    nonempty_geometricPoint_of_hom
      (coherentActionUnderlyingMap Tgrp Z'.stack Z'.action Z.stack Z.action h).left hZ'
  obtain ⟨b', hc⟩ := exists_stablePair_codim_gt (k := k) (r := r) i
    Z'.toStackOver.chowDimension (max (Z'.toStackOver.chowDimension - (i - (j : ℤ)))
      (Z.toStackOver.chowDimension - (i - (j : ℤ))))
  have hb' : Z'.toStackOver.chowDimension - (i - (j : ℤ)) < (b'.codim : ℤ) := by omega
  have hb : Z.toStackOver.chowDimension - (i - (j : ℤ)) < (b'.codim : ℤ) := by omega
  have stable : Z.toStackOver.chowDimension - i < (b'.codim : ℤ) := by omega
  erw [equivariantChowTotalMap_lof,
    chernFamily_apply_lof X E j (EquivariantChowTest.mk Z g) i hZ
      ⟨b'.codim, stable, b'.pair, b'.classifying, b'.classifies⟩ hb,
    chernFamily_apply_lof X E j (EquivariantChowTest.mk Z' (h ≫ g)) i hZ' b' hb',
    equivariantChowTotalMap_lof]
  exact congrArg _ (stageChern_pushforward X E j Z' Z h hh g i hZ' hZ b' hb' hb stable x)

end HodgeAtoms.Stack
