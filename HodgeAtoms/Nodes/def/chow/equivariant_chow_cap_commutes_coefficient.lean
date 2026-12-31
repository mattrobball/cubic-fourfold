module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring.api
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_character_totspace
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_character_totspace_stage
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_flat_pullback_public.equivariantChowFlatPullback.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward_public.equivariantChowPushforward.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.equivariantChow_mixedFunctoriality
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.chern_class_lof
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.addCommGroupAdditiveCharacter.coefficient_map.chern
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_cap_commutes_character
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_proper_cap
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772.api
import HodgeAtoms.Nodes.«def».chow.commute_generators
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.addCommGroupAdditiveCharacter.api
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "AH" X:max => (equivariantChowTotalModule X : Type _)
local notation "inc[" Z ", " i "]" => DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Z v) i

/-- On the character total space over `X`, pushforward along the zero section is pullback of the
cap by the character, and pullback along the projection is injective. -/
theorem equivariantChowCharacterTotSpace_formula_and_inj
    (X : AffineEquivariantDMStack k r)
    (χ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) :
    let L := equivariantChowCharacterTotSpace X χ
    let p := equivariantChowCharacterTotSpaceProj X χ
    let s := equivariantChowCharacterTotSpaceZero X χ
    ∀ (hpflat : IsFlatMorphismDMStacks
        (coherentActionUnderlyingMap Tgrp L.stack L.action X.stack X.action p).left)
      (hpdim : IsPureRelativeDimensionDMStacks
        (coherentActionUnderlyingMap Tgrp L.stack L.action X.stack X.action p).left 1)
      (hsproper : IsProperMorphismDMStacks X.isDM L.isDM
        (coherentActionUnderlyingMap Tgrp X.stack X.action L.stack L.action s)),
      (∀ y : AH X,
        equivariantChowTotalMap X L id (equivariantChowPushforward X L s hsproper) y =
          equivariantChowTotalFlat L X p hpflat 1 hpdim
            (equivariantOpCap X (equivariantChowCoefficientMap X
              (equivariantChowCharacterGenerator χ)) y)) ∧
      Function.Injective (equivariantChowTotalFlat L X p hpflat 1 hpdim) := by
  intro L p s hpflat hpdim hsproper
  by_cases hX : Nonempty (GeometricPoint X.toStackOver.X)
  swap
  · have : ∀ i : ℤ, Subsingleton (EquivariantChowGroup X i) :=
      fun i => equivariantChowGroup_subsingleton X i hX
    have : Subsingleton (AH X) := by
      change Subsingleton (DirectSum ℤ (fun i => EquivariantChowGroup X i))
      exact ⟨fun a b => DirectSum.ext_component ℚ fun i => Subsingleton.elim _ _⟩
    refine ⟨fun y => ?_, fun a b _ => Subsingleton.elim a b⟩
    rw [Subsingleton.elim y 0]
    simp only [map_zero]
  have hL : Nonempty (GeometricPoint L.toStackOver.X) := by
    obtain ⟨P⟩ := hX
    letI := P.instField
    letI := P.instIsAlgClosed
    exact ⟨{ K := P.K, point := (P.point.vcomp
      (coherentActionUnderlyingMap Tgrp X.stack X.action L.stack L.action s).left) }⟩
  -- the stage data at a stable pair
  have stage : ∀ {v d : ℤ} (a : EdidinGrahamStablePair (K := k) r v d),
      let qX := stackActionQuotientForget Tgrp X.stack X.action
      let qL := stackActionQuotientForget Tgrp L.stack L.action
      let mP : StackOver.Hom (a.mixed qL) (a.mixed qX) :=
        stackActionMixedQuotientMapAlong Tgrp L.stack L.action a.classifying X.stack X.action p
      let mS : StackOver.Hom (a.mixed qX) (a.mixed qL) :=
        stackActionMixedQuotientMapAlong Tgrp X.stack X.action a.classifying L.stack L.action s
      ∃ (hMX : IsSeparatedDMFiniteType (a.mixed qX)) (hML : IsSeparatedDMFiniteType (a.mixed qL))
        (hflat : IsFlatMorphismDMStacks mP.left) (hdim : IsPureRelativeDimensionDMStacks mP.left 1)
        (hsm : IsProperMorphismDMStacks hMX hML mS),
        ∀ (hr : ∀ (x : (a.mixed qX).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
            ((stackFiniteLocallyFree_pullback (a.toQuotient qX).left
              (stackFiniteLocallyFree_pullback qX.left
                (torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ))).pullback
                  x).rank t = 1),
          (∀ e : ℤ, Function.Injective
            (rationalChowFlatPullback hML hMX mP hflat 1 hdim e)) ∧
          (∀ (e : ℤ) (α : rationalChowGroup (a.mixed qX).X e),
            chowProperPushforward k e hMX hML mS hsm α =
              rationalChowReindex
                (show e - ((1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) = e by omega)
                (rationalChowFlatPullback hML hMX mP hflat 1 hdim (e - ((1 : ℕ) : ℤ))
                  (chernOperationsDMStacks (a.mixed qX) hMX
                    (stackFiniteLocallyFree_pullback (a.toQuotient qX).left
                      (stackFiniteLocallyFree_pullback qX.left
                        (torusCharacterLine
                          (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ))) 1 hr 1 e α))) := by
    intro v d a qX qL mP mS
    have hp := equivariantChow_mixedFunctoriality a.pair a.classifying a.classifies
      L.stack X.stack L.action X.action L.isDM X.isDM p
    have hs := equivariantChow_mixedFunctoriality a.pair a.classifying a.classifies
      X.stack L.stack X.action L.action X.isDM L.isDM s
    have hf := hp.2.2.2.2.1 1 hpflat hpdim
    exact ⟨hp.2.1, hp.1, hf.1, hf.2, hs.2.2.2.1 hs.1 hs.2.1 hsproper, fun hr =>
      mixedQuotient_characterTotSpace_stage X χ a.classifying hp.2.1 hp.1 hf.1 hf.2
        (hs.2.2.2.1 hs.1 hs.2.1 hsproper) hr⟩
  have rank : ∀ {v d : ℤ} (a : EdidinGrahamStablePair (K := k) r v d),
      let qX := stackActionQuotientForget Tgrp X.stack X.action
      ∀ (x : (a.mixed qX).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        ((stackFiniteLocallyFree_pullback (a.toQuotient qX).left
          (stackFiniteLocallyFree_pullback qX.left
            (torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ))).pullback
              x).rank t = 1 := by
    intro v d a qX x t
    exact stackFiniteLocallyFree_pullback_rank (a.toQuotient qX).left _ 1 (fun y w =>
      stackFiniteLocallyFree_pullback_rank qX.left _ 1
        (fun z u => torusCharacterLine_rank χ z u) y w) x t
  -- flat pullback in degree `j` is injective, and is computed at a stable pair
  have flatData : ∀ j : ℤ,
      ∃ (aY : EdidinGrahamStablePair (K := k) r j X.toStackOver.chowDimension)
        (stable : L.toStackOver.chowDimension - (j + ((1 : ℕ) : ℤ)) < (aY.codim : ℤ)),
        equivariantChowFlatPullback L X p hpflat 1 hpdim j =
          equivariantChowFlatPullbackAtStablePair L X p hpflat 1 hpdim j hX hL aY stable :=
    fun j => equivariantChowFlatPullback_exists_stablePair L X p hpflat 1 hpdim j hX hL
  have flatInj : ∀ j : ℤ, Function.Injective (equivariantChowFlatPullback L X p hpflat 1 hpdim j) := by
    intro j y y' h
    obtain ⟨aY, stable, heq⟩ := flatData j
    obtain ⟨hMX, hML, hflat, hdim, hsm, hst⟩ := stage aY
    have hinj := (hst (rank aY)).1
    rw [heq] at h
    have h' := congrArg (equivariantChowEval L (j + ((1 : ℕ) : ℤ)) hL
      ⟨aY.codim, stable, aY.pair, aY.classifying, aY.classifies⟩) h
    rw [equivariantChowFlatPullbackAtStablePair_eval L X p hpflat 1 hpdim j hX hL aY stable
        hML hMX hflat hdim,
      equivariantChowFlatPullbackAtStablePair_eval L X p hpflat 1 hpdim j hX hL aY stable
        hML hMX hflat hdim] at h'
    apply (equivariantChowEval X j hX aY).injective
    apply hinj (j + aY.pair.dimension - r)
    have hre : ∀ {Y : StackInGroupoids.{u}} {m n : ℤ} (e : m = n),
        Function.Injective (rationalChowReindex (X := Y) e) := by
      intro Y m n e a b hab
      subst e
      rwa [rationalChowReindex_rfl, rationalChowReindex_rfl] at hab
    exact hre _ h'
  refine ⟨?_, ?_⟩
  swap
  · have comp : ∀ (z : AH X) (i : ℤ),
        DirectSum.component ℚ ℤ (fun v => EquivariantChowGroup L v) (i + ((1 : ℕ) : ℤ))
          (equivariantChowTotalFlat L X p hpflat 1 hpdim z) =
        equivariantChowFlatPullback L X p hpflat 1 hpdim i
          (DirectSum.component ℚ ℤ (fun v => EquivariantChowGroup X v) i z) := by
      intro z i
      have hlin : (DirectSum.component ℚ ℤ (fun v => EquivariantChowGroup L v)
            (i + ((1 : ℕ) : ℤ))).comp (equivariantChowTotalFlat L X p hpflat 1 hpdim) =
          (equivariantChowFlatPullback L X p hpflat 1 hpdim i).comp
            (DirectSum.component ℚ ℤ (fun v => EquivariantChowGroup X v) i) := by
        refine DirectSum.linearMap_ext ℚ fun j => LinearMap.ext fun x => ?_
        show DirectSum.component ℚ ℤ (fun v => EquivariantChowGroup L v) (i + ((1 : ℕ) : ℤ))
            (equivariantChowTotalFlat L X p hpflat 1 hpdim (inc[X, j] x)) =
          equivariantChowFlatPullback L X p hpflat 1 hpdim i
            (DirectSum.component ℚ ℤ (fun v => EquivariantChowGroup X v) i (inc[X, j] x))
        rw [equivariantChowTotalFlat_lof]
        by_cases h : j = i
        · subst h
          rw [DirectSum.component.lof_self, DirectSum.component.lof_self]
        · have h' : j + ((1 : ℕ) : ℤ) ≠ i + ((1 : ℕ) : ℤ) := by omega
          rw [DirectSum.component.of, DirectSum.component.of, dif_neg h', dif_neg h, map_zero]
      exact LinearMap.congr_fun hlin z
    intro a b hab
    refine DirectSum.ext_component ℚ fun i => flatInj i ?_
    rw [← comp, ← comp, hab]
  intro y
  have hlin : equivariantChowTotalMap X L id (equivariantChowPushforward X L s hsproper) =
      (equivariantChowTotalFlat L X p hpflat 1 hpdim).comp
        (equivariantOpCap X (equivariantChowCoefficientMap X
          (equivariantChowCharacterGenerator χ))) := by
    refine DirectSum.linearMap_ext ℚ fun i => LinearMap.ext fun x => ?_
    show equivariantChowTotalMap X L id (equivariantChowPushforward X L s hsproper) (inc[X, i] x) =
      equivariantChowTotalFlat L X p hpflat 1 hpdim
        (equivariantOpCap X (equivariantChowCoefficientMap X
          (equivariantChowCharacterGenerator χ)) (inc[X, i] x))
    obtain ⟨j, rfl⟩ : ∃ j : ℤ, i = j + ((1 : ℕ) : ℤ) := ⟨i - ((1 : ℕ) : ℤ), by omega⟩
    obtain ⟨aY, stable, heq⟩ := flatData j
    have haX : X.toStackOver.chowDimension - (j + ((1 : ℕ) : ℤ)) < (aY.codim : ℤ) := by
      have := aY.stableRange
      omega
    let aZ : EdidinGrahamStablePair (K := k) r (j + ((1 : ℕ) : ℤ)) X.toStackOver.chowDimension :=
      ⟨aY.codim, haX, aY.pair, aY.classifying, aY.classifies⟩
    obtain ⟨hMX, hML, hflat, hdim, hsm, hst⟩ := stage aY
    have hform := (hst (rank aY)).2
    have cap : ∀ (v w : ℤ) (hvw : v - ((1 : ℕ) : ℤ) = w)
        (a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension)
        (ha : X.toStackOver.chowDimension - w < (a.codim : ℤ))
        (hM : IsSeparatedDMFiniteType (a.mixed (stackActionQuotientForget Tgrp X.stack X.action)))
        (hrk : ∀ (x : (a.mixed (stackActionQuotientForget Tgrp X.stack
            X.action)).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
          ((stackFiniteLocallyFree_pullback (a.toQuotient
            (stackActionQuotientForget Tgrp X.stack X.action)).left
            (stackFiniteLocallyFree_pullback
              (stackActionQuotientForget Tgrp X.stack X.action).left
              (torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ))).pullback
                x).rank t = 1)
        (hdeg : v + a.pair.dimension - r - ((1 : ℕ) : ℤ) = w + a.pair.dimension - r)
        (z : EquivariantChowGroup X v),
        equivariantOpCap X (equivariantChowCoefficientMap X
            (equivariantChowCharacterGenerator χ)) (inc[X, v] z) =
          inc[X, w] ((equivariantChowEval X w hX
              ⟨a.codim, ha, a.pair, a.classifying, a.classifies⟩).symm
            (rationalChowReindex hdeg
              (chernOperationsDMStacks _ hM
                (stackFiniteLocallyFree_pullback (a.toQuotient
                  (stackActionQuotientForget Tgrp X.stack X.action)).left
                  (stackFiniteLocallyFree_pullback
                    (stackActionQuotientForget Tgrp X.stack X.action).left
                    (torusCharacterLine
                      (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ))) 1 hrk 1
                (v + a.pair.dimension - r) (equivariantChowEval X v hX a z)))) := by
      intro v w hvw a ha hM hrk hdeg z
      subst hvw
      rw [equivariantChowCoefficientMap_characterGenerator_eq_chernClass]
      exact equivariantOpCap_chernClass_lof X _ 1 v hX a ha hM hrk hdeg z
    have hdeg : j + ((1 : ℕ) : ℤ) + (aZ.pair.dimension : ℤ) - r - ((1 : ℕ) : ℤ) =
        j + aZ.pair.dimension - r := by omega
    rw [equivariantChowTotalMap_lof,
      cap (j + ((1 : ℕ) : ℤ)) j (by omega) aZ aY.stableRange hMX (rank aZ) hdeg x,
      equivariantChowTotalFlat_lof]
    change inc[L, j + ((1 : ℕ) : ℤ)] _ = inc[L, j + ((1 : ℕ) : ℤ)] _
    congr 1
    apply (equivariantChowEval L (j + ((1 : ℕ) : ℤ)) hL
      ⟨aY.codim, stable, aY.pair, aY.classifying, aY.classifies⟩).injective
    rw [equivariantChowPushforward_atAnyStablePair X L s hsproper (j + ((1 : ℕ) : ℤ)) hX hL aZ
        stable,
      equivariantChowPushforwardAtStablePair_eval X L s hsproper (j + ((1 : ℕ) : ℤ)) hX hL aZ
        stable hMX hML hsm,
      heq, equivariantChowFlatPullbackAtStablePair_eval L X p hpflat 1 hpdim j hX hL aY stable
        hML hMX hflat hdim]
    have heval : ∀ w : rationalChowGroup (aY.mixed
          (stackActionQuotientForget Tgrp X.stack X.action)).X (j + aY.pair.dimension - r),
        equivariantChowEval X j hX aY ((equivariantChowEval X j hX
          ⟨aZ.codim, aY.stableRange, aZ.pair, aZ.classifying, aZ.classifies⟩).symm w) = w :=
      fun w => (equivariantChowEval X j hX aY).apply_symm_apply w
    rw [heval]
    refine (hform _ _).trans ?_
    have hmove : ∀ {e e' n : ℤ} (h : e = e') (h1 : e' + ((1 : ℕ) : ℤ) = n)
        (h2 : e + ((1 : ℕ) : ℤ) = n)
        (z : rationalChowGroup (aY.mixed (stackActionQuotientForget Tgrp X.stack X.action)).X e),
        rationalChowReindex h1 (rationalChowFlatPullback hML hMX
            (stackActionMixedQuotientMapAlong Tgrp L.stack L.action aY.classifying X.stack
              X.action p) hflat 1 hdim e' (rationalChowReindex h z)) =
          rationalChowReindex h2 (rationalChowFlatPullback hML hMX
            (stackActionMixedQuotientMapAlong Tgrp L.stack L.action aY.classifying X.stack
              X.action p) hflat 1 hdim e z) := by
      intro e e' n h h1 h2 z
      subst h
      rw [rationalChowReindex_rfl]
    exact (hmove _ _ _ _).symm
  exact LinearMap.congr_fun hlin y

/-- The zero-section argument with the plus sign: if `s_* y = p^*(c₁ y)` for the character
operator and `p^*` is injective, then every operational class commutes with that operator. -/
theorem equivariantChowOperatorAt_commutes_character_of_totSpace_pos
    (X : AffineEquivariantDMStack k r) (c : equivariantOperationalChowRing X)
    (χ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))))
    (Z : AffineEquivariantDMStack k r) (g : Z.action.action ⟶ X.action.action)
    (L : AffineEquivariantDMStack k r) (p : L.action.action ⟶ Z.action.action)
    (s : Z.action.action ⟶ L.action.action)
    (hpflat : IsFlatMorphismDMStacks
      (coherentActionUnderlyingMap Tgrp L.stack L.action Z.stack Z.action p).left)
    (hpdim : IsPureRelativeDimensionDMStacks
      (coherentActionUnderlyingMap Tgrp L.stack L.action Z.stack Z.action p).left 1)
    (hsproper : IsProperMorphismDMStacks Z.isDM L.isDM
      (coherentActionUnderlyingMap Tgrp Z.stack Z.action L.stack L.action s))
    (hsp : s ≫ p ≅ 𝟙 Z.action.action)
    (hformula : ∀ y : AH Z,
      equivariantChowTotalMap Z L id (equivariantChowPushforward Z L s hsproper) y =
        equivariantChowTotalFlat L Z p hpflat 1 hpdim
          (equivariantChowOperatorAt
            (equivariantChowCoefficientMap X (equivariantChowCharacterGenerator χ)).val Z g y))
    (hinj : Function.Injective (equivariantChowTotalFlat L Z p hpflat 1 hpdim))
    (y : AH Z) :
    equivariantChowOperatorAt c.val Z g
        (equivariantChowOperatorAt
          (equivariantChowCoefficientMap X (equivariantChowCharacterGenerator χ)).val Z g y) =
      equivariantChowOperatorAt
          (equivariantChowCoefficientMap X (equivariantChowCharacterGenerator χ)).val Z g
        (equivariantChowOperatorAt c.val Z g y) := by
  obtain ⟨h1, hproper, hflat, -⟩ := equivariantOperationalChow_isNatural X c
  have heq : equivariantChowOperatorAt c.val Z (s ≫ (p ≫ g)) =
      equivariantChowOperatorAt c.val Z g :=
    h1 Z _ _ ⟨(Bicategory.associator s p g).symm ≪≫ Bicategory.whiskerRightIso hsp g ≪≫
      Bicategory.leftUnitor g⟩
  have h2 : ∀ x : AH Z,
      equivariantChowOperatorAt c.val L (p ≫ g)
          (equivariantChowTotalMap Z L id (equivariantChowPushforward Z L s hsproper) x) =
        equivariantChowTotalMap Z L id (equivariantChowPushforward Z L s hsproper)
          (equivariantChowOperatorAt c.val Z g x) := by
    intro x
    have h := hproper Z L s hsproper (p ≫ g) x
    dsimp only at h
    rwa [heq] at h
  have h3 : ∀ x : AH Z,
      equivariantChowOperatorAt c.val L (p ≫ g)
          (equivariantChowTotalFlat L Z p hpflat 1 hpdim x) =
        equivariantChowTotalFlat L Z p hpflat 1 hpdim
          (equivariantChowOperatorAt c.val Z g x) :=
    fun x => hflat L Z p hpflat 1 hpdim g x
  have e1 := hformula y
  have e2 := hformula (equivariantChowOperatorAt c.val Z g y)
  have e3 := h2 y
  have e4 := h3 (equivariantChowOperatorAt
    (equivariantChowCoefficientMap X (equivariantChowCharacterGenerator χ)).val Z g y)
  apply hinj
  show equivariantChowTotalFlat L Z p hpflat 1 hpdim
        (equivariantChowOperatorAt c.val Z g
          (equivariantChowOperatorAt
            (equivariantChowCoefficientMap X (equivariantChowCharacterGenerator χ)).val Z g y)) =
      equivariantChowTotalFlat L Z p hpflat 1 hpdim
        (equivariantChowOperatorAt
          (equivariantChowCoefficientMap X (equivariantChowCharacterGenerator χ)).val Z g
          (equivariantChowOperatorAt c.val Z g y))
  rw [← e2, ← e3, e1, e4]

/-- Cap by an operational class commutes with cap by the coefficients pulled back from the
equivariant point. -/
theorem equivariantOpCap_commute_coefficient (X : AffineEquivariantDMStack k r)
    (c : equivariantOperationalChowRing X) (a : EquivariantChowCoefficients.{u} r) (x : AH X) :
    equivariantOpCap X c (equivariantOpCap X (equivariantChowCoefficientMap X a) x) =
      equivariantOpCap X (equivariantChowCoefficientMap X a) (equivariantOpCap X c x) := by
  have h : ∀ a, Commute (equivariantOpCap X c)
      (((equivariantOpCap X).comp (equivariantChowCoefficientMap X)) a) := by
    refine (HodgeAtoms.commute_symAlg_apply_iff _ _).mpr fun χ => ?_
    rw [← equivariantChowCharacterGenerator_eq χ]
    refine LinearMap.ext fun y => ?_
    have hp := equivariantChowCharacterTotSpace_maps_properties X χ
    obtain ⟨hform, hinj⟩ :=
      equivariantChowCharacterTotSpace_formula_and_inj X χ hp.1 hp.2.1 hp.2.2.1
    exact equivariantChowOperatorAt_commutes_character_of_totSpace_pos X c χ X
      (𝟙 X.action.action) (equivariantChowCharacterTotSpace X χ)
      (equivariantChowCharacterTotSpaceProj X χ) (equivariantChowCharacterTotSpaceZero X χ)
      hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.some hform hinj y
  exact LinearMap.congr_fun (h a) x

end HodgeAtoms.Stack
