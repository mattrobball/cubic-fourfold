module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.conormalSurjectionPullback
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.addCommGroupAdditiveCharacter
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.conormalSurjectionPullback.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.shiftedStablePair
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.cap_comm_aux
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory DirectSum Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "inc[" Z ", " i "]" => DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup Z j) i

/-- Inverse-evaluation isomorphisms at two stable pairs sharing the same underlying
representation pair and classifying map, for equal Chow degrees, agree in the total
equivariant Chow module after degree reindexing. -/
private theorem lof_eval_symm_same_pair {F : AffineEquivariantDMStack k r}
    {d₁ d₂ : ℤ} (h : d₁ = d₂)
    (hF : Nonempty (GeometricPoint F.toStackOver.X))
    (a : EdidinGrahamStablePair (K := k) r d₁ F.toStackOver.chowDimension)
    (sr₂ : F.toStackOver.chowDimension - d₂ < (a.codim : ℤ))
    (hdeg : d₁ + (a.pair.dimension : ℤ) - (r : ℤ) = d₂ + (a.pair.dimension : ℤ) - (r : ℤ))
    (u : rationalChowGroup
      (a.mixed (stackActionQuotientForget Tgrp F.stack F.action)).X
      (d₁ + (a.pair.dimension : ℤ) - (r : ℤ))) :
    inc[F, d₁] ((equivariantChowEval F d₁ hF a).symm u) =
      inc[F, d₂] ((equivariantChowEval F d₂ hF
        ⟨a.codim, sr₂, a.pair, a.classifying, a.classifies⟩).symm
        (rationalChowReindex hdeg u)) := by
  subst h
  cases a
  rw [rationalChowReindex_rfl]

/-- Pair-abstracted step for `conormalSurjectionPullback_cap_characterGenerator`, avoiding
unfolding `mkStandardStablePair` in the kernel. -/
private theorem conormalSurjectionPullback_cap_characterGenerator_at_pair
    {F X : AffineEquivariantDMStack k r}
    (i : F.action.action ⟶ X.action.action)
    (hi : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i).left)
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X}
    (q : StackConormalSurjection (equivariantQuotientMap F X i) N) (s : ℕ)
    (hN : ∀ (x : Pseudofunctor.CoGrothendieck
      (stackActionQuotient Tgrp F.stack F.action).X.toSchPseudofunctor) (t : x.base),
        (N.pullback x).rank t = s)
    (χ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))))
    (v : ℤ) (y : EquivariantChowGroup X v) (y' : EquivariantChowGroup X (v - 1))
    (hy' : equivariantOpCap X
        (equivariantChowCoefficientMap X (equivariantChowCharacterGenerator χ))
        (inc[X, v] y) =
      inc[X, v - 1] y')
    (hF : Nonempty (GeometricPoint F.toStackOver.X))
    (hX : Nonempty (GeometricPoint X.toStackOver.X))
    (a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension)
    (hcX' : X.toStackOver.chowDimension - (v - 1) < (a.codim : ℤ))
    (hcF : F.toStackOver.chowDimension - (v - (s : ℤ)) < (a.codim : ℤ))
    (hcF' : F.toStackOver.chowDimension - ((v - 1) - (s : ℤ)) < (a.codim : ℤ))
    (hcF'' : F.toStackOver.chowDimension - ((v - (s : ℤ)) - 1) < (a.codim : ℤ))
    (G : NormalConeEmbeddingInBundle
      (stackActionMixedQuotientMapAlong Tgrp F.stack F.action a.classifying X.stack X.action i)
      ((F.comparisons (v - (s : ℤ))).mixedDM (shiftedStablePair s a hcF)) s
      (stackFiniteLocallyFree_pullback
        ((shiftedStablePair s a hcF).toQuotient
          (stackActionQuotientForget Tgrp F.stack F.action)).left N))
    (hG : IsMixedConeEmbedding q a hcF G) :
    inc[F, (v - 1) - (s : ℤ)]
        (conormalSurjectionPullback i hi q s hN (v - 1) y') =
      equivariantOpCap F
        (equivariantChowCoefficientMap F (equivariantChowCharacterGenerator χ))
        (inc[F, v - (s : ℤ)] (conormalSurjectionPullback i hi q s hN v y)) := by
  let aX' : EdidinGrahamStablePair (K := k) r (v - 1) X.toStackOver.chowDimension :=
    ⟨a.codim, hcX', a.pair, a.classifying, a.classifies⟩
  let qX := stackActionQuotientForget Tgrp X.stack X.action
  let qF := stackActionQuotientForget Tgrp F.stack F.action
  let E := torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ
  let L_MX := stackFiniteLocallyFree_pullback (a.toQuotient qX).left
    (stackFiniteLocallyFree_pullback qX.left E)
  let L_MF := stackFiniteLocallyFree_pullback
    ((shiftedStablePair s a hcF).toQuotient qF).left
    (stackFiniteLocallyFree_pullback qF.left E)
  have hL_MX : ∀ (x : (a.mixed qX).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (L_MX.pullback x).rank t = 1 :=
    fun x t => stackFiniteLocallyFree_pullback_rank _ _ 1
      (fun y' s' => stackFiniteLocallyFree_pullback_rank _ _ 1
        (fun z' s' => torusCharacterLine_rank χ z' s') y' s') x t
  have hL_MF : ∀ (x : ((shiftedStablePair s a hcF).mixed qF).X.toSchPseudofunctor.CoGrothendieck)
      (t : x.base), (L_MF.pullback x).rank t = 1 :=
    fun x t => stackFiniteLocallyFree_pullback_rank _ _ 1
      (fun y' s' => stackFiniteLocallyFree_pullback_rank _ _ 1
        (fun z' s' => torusCharacterLine_rank χ z' s') y' s') x t
  have hG' := isMixedConeEmbedding_shift_degree q a hcX' hcF hcF' G hG
  have hdegX : v + (a.pair.dimension : ℤ) - (r : ℤ) - 1 =
      (v - 1) + (a.pair.dimension : ℤ) - (r : ℤ) := by omega
  have h1X := equivariantOpCap_characterGenerator_lof X χ v hX a hcX' hdegX y
  have hy'eq : y' = (equivariantChowEval X (v - 1) hX aX').symm
      (rationalChowReindex (X := (a.mixed qX).X) hdegX
        (chernOperationsDMStacks (a.mixed qX) ((X.comparisons v).mixedDM a)
          L_MX 1 hL_MX 1 (v + (a.pair.dimension : ℤ) - (r : ℤ))
          (equivariantChowEval X v hX a y))) := by
    have hEq := hy'.symm.trans h1X
    rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of] at hEq
    exact DirectSum.of_injective (β := fun j => ↥(EquivariantChowGroup X j)) (v - 1) hEq
  have hdegF0 : (v - (s : ℤ)) + (a.pair.dimension : ℤ) - (r : ℤ) - 1 =
      (v - (s : ℤ)) - 1 + (a.pair.dimension : ℤ) - (r : ℤ) := by omega
  have hdegShift : (v - 1) - (s : ℤ) + (a.pair.dimension : ℤ) - (r : ℤ) =
      (v - (s : ℤ)) - 1 + (a.pair.dimension : ℤ) - (r : ℤ) := by omega
  have hdegRec : v + (a.pair.dimension : ℤ) - (r : ℤ) - (s : ℤ) =
      v - (s : ℤ) + (a.pair.dimension : ℤ) - (r : ℤ) := by omega
  have hdegL : (v - 1) + (a.pair.dimension : ℤ) - (r : ℤ) - (s : ℤ) =
      (v - 1) - (s : ℤ) + (a.pair.dimension : ℤ) - (r : ℤ) := by omega
  have eiso : Nonempty (L_MF.carrier ≅
      (stackFiniteLocallyFree_pullback
        (stackActionMixedQuotientMapAlong Tgrp F.stack F.action a.classifying
          X.stack X.action i).left L_MX).carrier) :=
    ⟨(mixed_characterLine_pullback_carrierIso i χ (v := v) a hcF).some.symm⟩
  rw [conormalSurjectionPullback_eq_at i hi q s hN (v - 1) hX hF aX' hcF' G hG',
    conormalSurjectionPullback_eq_at i hi q s hN v hX hF a hcF G hG,
    movingPullbackAtMixedPair_eval i N s (v - 1) hX hF aX' hcF' G _,
    movingPullbackAtMixedPair_eval i N s v hX hF a hcF G _,
    hy'eq]
  erw [LinearEquiv.apply_symm_apply]
  rw [equivariantOpCap_characterGenerator_lof F χ (v - (s : ℤ)) hF (shiftedStablePair s a hcF)
      hcF'' hdegF0 _,
    LinearEquiv.apply_symm_apply,
    lof_eval_symm_same_pair (show (v - 1) - (s : ℤ) = (v - (s : ℤ)) - 1 by omega) hF
      (shiftedStablePair s aX' hcF') hcF'' hdegShift]
  exact congrArg (fun u =>
    inc[F, (v - (s : ℤ)) - 1]
      ((equivariantChowEval F ((v - (s : ℤ)) - 1) hF
        ⟨a.codim, hcF'', a.pair, a.classifying, a.classifies⟩).symm u))
    (cap_comm_mixed_stage_eq ((X.comparisons v).mixedDM a) G L_MX hL_MX L_MF hL_MF eiso
      hdegX hdegL hdegShift hdegRec hdegF0 (equivariantChowEval X v hX a y))

/-- The cap of a degree-one character generator commutes with the constant-rank
equivariant conormal-surjection pullback. -/
theorem conormalSurjectionPullback_cap_characterGenerator
    {F X : AffineEquivariantDMStack k r}
    (i : F.action.action ⟶ X.action.action)
    (hi : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i).left)
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X}
    (q : StackConormalSurjection (equivariantQuotientMap F X i) N) (s : ℕ)
    (hN : ∀ (x : Pseudofunctor.CoGrothendieck
      (stackActionQuotient Tgrp F.stack F.action).X.toSchPseudofunctor) (t : x.base),
        (N.pullback x).rank t = s)
    (χ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))))
    (v : ℤ) (y : EquivariantChowGroup X v) (y' : EquivariantChowGroup X (v - 1))
    (hy' : equivariantOpCap X
        (equivariantChowCoefficientMap X (equivariantChowCharacterGenerator χ))
        (inc[X, v] y) =
      inc[X, v - 1] y') :
    inc[F, (v - 1) - (s : ℤ)]
        (conormalSurjectionPullback i hi q s hN (v - 1) y') =
      equivariantOpCap F
        (equivariantChowCoefficientMap F (equivariantChowCharacterGenerator χ))
        (inc[F, v - (s : ℤ)] (conormalSurjectionPullback i hi q s hN v y)) := by
  classical
  by_cases hF : Nonempty (GeometricPoint F.toStackOver.X)
  · by_cases hX : Nonempty (GeometricPoint X.toStackOver.X)
    · let M := max (X.toStackOver.chowDimension - (v - 1))
        (F.toStackOver.chowDimension - ((v - 1) - (s : ℤ)))
      have hcast : ((max M 0).toNat : ℤ) = max M 0 := Int.toNat_of_nonneg (le_max_right _ _)
      have hb1 : X.toStackOver.chowDimension - (v - 1) ≤ max M 0 :=
        le_trans (le_max_left _ _) (le_max_left _ _)
      have hb2 : F.toStackOver.chowDimension - ((v - 1) - (s : ℤ)) ≤ max M 0 :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      have hcX : X.toStackOver.chowDimension - v < ((max M 0).toNat + 1 : ℤ) := by
        rw [hcast]; omega
      have hcX' : X.toStackOver.chowDimension - (v - 1) < ((max M 0).toNat + 1 : ℤ) := by
        rw [hcast]; omega
      have hcF : F.toStackOver.chowDimension - (v - (s : ℤ)) < ((max M 0).toNat + 1 : ℤ) := by
        rw [hcast]; omega
      have hcF' : F.toStackOver.chowDimension - ((v - 1) - (s : ℤ)) < ((max M 0).toNat + 1 : ℤ) := by
        rw [hcast]; omega
      have hcF'' : F.toStackOver.chowDimension - ((v - (s : ℤ)) - 1) < ((max M 0).toNat + 1 : ℤ) := by
        rw [hcast]; omega
      let a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension :=
        mkStandardStablePair v X.toStackOver.chowDimension ((max M 0).toNat + 1) hcX
      obtain ⟨G, hG⟩ := exists_isMixedConeEmbedding i hi q s hN v a hcF
      exact conormalSurjectionPullback_cap_characterGenerator_at_pair i hi q s hN χ v y y' hy'
        hF hX a hcX' hcF hcF' hcF'' G hG
    · rw [conormalSurjectionPullback_eq_zero_of_source_empty i hi q s hN (v - 1) hX,
        conormalSurjectionPullback_eq_zero_of_source_empty i hi q s hN v hX]
      simp only [LinearMap.zero_apply, map_zero]
      exact (map_zero _).symm
  · haveI : ∀ j : ℤ, Subsingleton (EquivariantChowGroup F j) :=
      fun j => equivariantChowGroup_subsingleton F j hF
    have hzero : ∀ z : ↥(equivariantChowTotalModule F), z = 0 := by
      intro z
      have hz : ∀ w : DirectSum ℤ (fun i => EquivariantChowGroup F i), w = 0 := by
        intro w
        refine DirectSum.induction_on w rfl (fun j m => ?_) (fun a b ha hb => ?_)
        · rw [Subsingleton.elim m 0]; exact map_zero _
        · rw [ha, hb, add_zero]
      exact hz z
    exact (hzero _).trans (hzero _).symm

end HodgeAtoms.Stack
