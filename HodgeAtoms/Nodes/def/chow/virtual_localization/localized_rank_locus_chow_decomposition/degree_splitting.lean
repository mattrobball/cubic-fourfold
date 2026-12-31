module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Field.Defs
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rank_locus_chow_decomposition.rank_partition
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rank_locus_chow_decomposition.chow_splitting
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rank_locus_chow_decomposition.image
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.comparisons
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_stable_evaluation
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval.api
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward_public.equivariantChowPushforward.api
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_quotient_square
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.mixed_proper
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.zero_section_closed.open_immersion_fibre
public import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.representable_open_immersion_two_cartesian
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.transport
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.torsor_equivariant_iso
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory MonObj Pseudofunctor.StrongTrans BigOperators

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- For every degree, the equivariant Chow groups admit projections onto the rank loci that
split the equivariant proper pushforwards over the finite support of geometric points. -/
theorem exists_degree_splitting (F : AffineEquivariantDMStack k r)
    (N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X)
    (A : Finset ℕ) (hA : ∀ s, s ∈ A ↔ Nonempty (GeometricPoint
      (equivariantRankLocus F N s).locus.toStackOver.X)) (i : ℤ) :
    ∃ p : ∀ s, EquivariantChowGroup F i →ₗ[ℚ]
        EquivariantChowGroup (equivariantRankLocus F N s).locus i,
      (∀ s ∈ A, ∀ z, p s (equivariantChowPushforward _ F (equivariantRankLocus F N s).inclusion
        (equivariantRankLocus F N s).proper i z) = z) ∧
      (∀ s ∈ A, ∀ t ∈ A, s ≠ t → ∀ z, p s (equivariantChowPushforward _ F
        (equivariantRankLocus F N t).inclusion (equivariantRankLocus F N t).proper i z) = 0) ∧
      ∀ x, ∑ s ∈ A, equivariantChowPushforward _ F (equivariantRankLocus F N s).inclusion
        (equivariantRankLocus F N s).proper i (p s x) = x := by
  classical
  let L : (s : ℕ) → EquivariantRankLocus F N s := fun s => equivariantRankLocus F N s
  by_cases hF : Nonempty (GeometricPoint F.toStackOver.X)
  · let dimF : ℤ := F.toStackOver.chowDimension
    let qF := stackActionQuotientForget Tgrp F.stack F.action
    let c : ℕ := (dimF - i).toNat +
      ∑ s ∈ A, ((L s).locus.toStackOver.chowDimension - i).toNat + 1
    have hFstable : dimF - i < (c : ℤ) := by
      have h1 : dimF - i ≤ ((dimF - i).toNat : ℤ) := Int.self_le_toNat _
      have hsum : (0 : ℤ) ≤ ((∑ s ∈ A,
          ((L s).locus.toStackOver.chowDimension - i).toNat : ℕ) : ℤ) := by
        exact_mod_cast Nat.zero_le _
      have hc : (c : ℤ) = ((dimF - i).toNat : ℤ) +
          ((∑ s ∈ A, ((L s).locus.toStackOver.chowDimension - i).toNat : ℕ) : ℤ) + 1 := by
        simp [c]
      omega
    have hLstable : ∀ s : A,
        (L s.1).locus.toStackOver.chowDimension - i < (c : ℤ) := by
      intro s
      have hle : ((L s.1).locus.toStackOver.chowDimension - i).toNat ≤
          ∑ t ∈ A, ((L t).locus.toStackOver.chowDimension - i).toNat :=
        Finset.single_le_sum (f := fun t => ((L t).locus.toStackOver.chowDimension - i).toNat)
          (fun t _ => Nat.zero_le _) s.2
      have h1 : (L s.1).locus.toStackOver.chowDimension - i ≤
          (((L s.1).locus.toStackOver.chowDimension - i).toNat : ℤ) :=
        Int.self_le_toNat _
      have h2 : (((L s.1).locus.toStackOver.chowDimension - i).toNat : ℤ) ≤
          ((∑ t ∈ A, ((L t).locus.toStackOver.chowDimension - i).toNat : ℕ) : ℤ) := by
        exact_mod_cast hle
      have hc : (c : ℤ) = ((dimF - i).toNat : ℤ) +
          ((∑ t ∈ A, ((L t).locus.toStackOver.chowDimension - i).toNat : ℕ) : ℤ) + 1 := by
        simp [c]
      omega
    let a : EdidinGrahamStablePair (K := k) r i dimF := mkStandardStablePair i dimF c hFstable
    have ha_codim : a.codim = c := rfl
    let aL : ∀ S : A, EdidinGrahamStablePair (K := k) r i
        (L S.1).locus.toStackOver.chowDimension := fun S =>
      ⟨a.codim, by
          rw [ha_codim]
          exact hLstable S,
        a.pair, a.classifying, a.classifies⟩
    let X : StackOver (Spec (CommRingCat.of k)) := a.mixed qF
    let M : StackFiniteLocallyFreeModule X.X :=
      stackFiniteLocallyFree_pullback (a.toQuotient qF).left N
    have hM : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (M.pullback x).rank t ∈ A := by
      intro x t
      obtain ⟨T, x₀⟩ := x
      let b : (stackActionQuotient Tgrp F.stack F.action).X.toSchPseudofunctor.CoGrothendieck :=
        ⟨T, ((a.toQuotient qF).left.app ⟨op T⟩).toFunctor.obj x₀⟩
      have hrank : (M.pullback ⟨T, x₀⟩).rank t = (N.pullback b).rank t :=
        rank_pullback_along_map_apply (a.toQuotient qF).left N T x₀ t
      rw [hrank]
      exact (hA ((N.pullback b).rank t)).mpr (quotient_rank_mem_support F N b t)
    obtain ⟨part, hpart⟩ := exists_rank_partition M A hM
    let Z : A → StackOver (Spec (CommRingCat.of k)) := fun s =>
      (aL s).mixed (stackActionQuotientForget Tgrp (L s.1).locus.stack (L s.1).locus.action)
    have hZ : ∀ s : A, IsSeparatedDMFiniteType (Z s) := by
      intro s
      exact ((L s.1).locus.comparisons i).mixedDM (aL s)
    have hX : IsSeparatedDMFiniteType X := (F.comparisons i).mixedDM a
    let f : ∀ s : A, StackOver.Hom (Z s) X := fun s =>
      stackActionMixedQuotientMapAlong Tgrp (L s.1).locus.stack (L s.1).locus.action
        a.classifying F.stack F.action (L s.1).inclusion
    have hi : ∀ s : A, representableOpenImmersion X.X.toSchPseudofunctor
        (Z s).X.toSchPseudofunctor (f s).left := by
      intro s
      have hsq := mixedQuotientMap_isTwoCartesian (L s.1).locus F (L s.1).inclusion a
      exact representableOpenImmersion_of_twoCartesian (isTwoCartesian_swap hsq)
        (representableOpenImmersion_equivariantQuotientMap (L s.1).inclusion (L s.1).isOpen)
    have hff : ∀ s b, ((f s).left.app b).toFunctor.Full ∧
        ((f s).left.app b).toFunctor.Faithful := by
      intro s b
      have h := representableOpenImmersion_fibre_fullyFaithful (f s).left (hi s) b.as.unop
      exact ⟨h.2, h.1⟩
    have hp : ∀ s : A, IsProperMorphismDMStacks (hZ s) hX (f s) := by
      intro s
      exact isProperMorphismDMStacks_stackActionMixedQuotientMapAlong Tgrp
        (L s.1).locus.stack (L s.1).locus.action a.classifying F.stack F.action
        (L s.1).inclusion (L s.1).locus.isDM F.isDM (hZ s) hX (L s.1).proper
    have hmem : ∀ (s : A) (T : Scheme.{u}) (x : X.X.toSchPseudofunctor.obj ⟨op T⟩),
        (∃ w, Nonempty (((f s).left.app ⟨op T⟩).toFunctor.obj w ≅ x)) ↔
          (part.piece s).objects.prop ⟨op T⟩ x := by
      intro s T x
      exact ((L s.1).mixed_mem_iff a T x).trans (hpart s T x).symm
    let d : ℤ := i + a.pair.dimension - r
    obtain ⟨p0, hp1, hp2, hp3⟩ :=
      exists_chow_splitting_of_partition hX part Z hZ f hff hi hp hmem d
    let evalF : EquivariantChowGroup F i ≃ₗ[ℚ] rationalChowGroup X.X d :=
      equivariantChowEval F i hF a
    let p : ∀ s : ℕ, EquivariantChowGroup F i →ₗ[ℚ]
        EquivariantChowGroup (L s).locus i := fun s =>
      if hs : s ∈ A then
        let S : A := ⟨s, hs⟩
        let evalS := equivariantChowEval (L s).locus i ((hA s).mp hs) (aL S)
        evalS.symm.toLinearMap ∘ₗ p0 S ∘ₗ evalF.toLinearMap
      else 0
    have eval_push : ∀ (s : ℕ) (hs : s ∈ A)
        (z : EquivariantChowGroup (L s).locus i),
        equivariantChowEval F i hF a
            (equivariantChowPushforward (L s).locus F (L s).inclusion (L s).proper i z) =
          chowProperPushforward k d (hZ ⟨s, hs⟩) hX (f ⟨s, hs⟩) (hp ⟨s, hs⟩)
            (equivariantChowEval (L s).locus i ((hA s).mp hs) (aL ⟨s, hs⟩) z) := by
      intro s hs z
      let S : A := ⟨s, hs⟩
      have hstab : F.toStackOver.chowDimension - i < (aL S).codim := by
        change F.toStackOver.chowDimension - i < a.codim
        rw [ha_codim]
        exact hFstable
      have hpush := equivariantChowPushforward_atAnyStablePair (L s).locus F
        (L s).inclusion (L s).proper i ((hA s).mp hs) hF (aL S) hstab
      rw [hpush]
      exact equivariantChowPushforwardAtStablePair_eval (L s).locus F
        (L s).inclusion (L s).proper i ((hA s).mp hs) hF (aL S) hstab (hZ S) hX (hp S) z
    have h1 : ∀ s ∈ A, ∀ z, p s (equivariantChowPushforward (L s).locus F
        (L s).inclusion (L s).proper i z) = z := by
      intro s hs z
      dsimp only [p]
      rw [dif_pos hs]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [eval_push s hs z, hp1 ⟨s, hs⟩]
      exact (equivariantChowEval (L s).locus i ((hA s).mp hs) (aL ⟨s, hs⟩)).symm_apply_apply z
    have h2 : ∀ s ∈ A, ∀ t ∈ A, s ≠ t → ∀ z,
        p s (equivariantChowPushforward (L t).locus F (L t).inclusion (L t).proper i z) = 0 := by
      intro s hs t ht hst z
      have hst' : (⟨s, hs⟩ : A) ≠ ⟨t, ht⟩ := by
        intro h
        exact hst (congrArg Subtype.val h)
      dsimp only [p]
      rw [dif_pos hs]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [eval_push t ht z, hp2 ⟨s, hs⟩ ⟨t, ht⟩ hst']
      simp
    have h3 : ∀ x, ∑ s ∈ A, equivariantChowPushforward (L s).locus F
        (L s).inclusion (L s).proper i (p s x) = x := by
      intro x
      refine (equivariantChowEval F i hF a).injective ?_
      rw [map_sum]
      have hsum : ∀ s (hs : s ∈ A), p s x =
          (equivariantChowEval (L s).locus i ((hA s).mp hs) (aL ⟨s, hs⟩)).symm
            (p0 ⟨s, hs⟩ (equivariantChowEval F i hF a x)) := by
        intro s hs
        dsimp only [p]
        rw [dif_pos hs]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
        rfl
      calc ∑ s ∈ A, equivariantChowEval F i hF a
            (equivariantChowPushforward (L s).locus F (L s).inclusion (L s).proper i (p s x))
          = ∑ S : A, chowProperPushforward k d (hZ S) hX (f S) (hp S)
              (equivariantChowEval (L S.1).locus i ((hA S.1).mp S.2) (aL S) (p S.1 x)) := by
            rw [Finset.sum_subtype A (p := fun s => s ∈ A) (fun _ => Iff.rfl)]
            refine Finset.sum_congr rfl (fun S _ => ?_)
            exact eval_push S.1 S.2 (p S.1 x)
        _ = ∑ S : A, chowProperPushforward k d (hZ S) hX (f S) (hp S)
              (p0 S (equivariantChowEval F i hF a x)) := by
            refine Finset.sum_congr rfl (fun S _ => ?_)
            rw [hsum S.1 S.2]
            exact congrArg (chowProperPushforward k d (hZ S) hX (f S) (hp S))
              ((equivariantChowEval (L S.1).locus i ((hA S.1).mp S.2) (aL S)).apply_symm_apply
                (p0 S (equivariantChowEval F i hF a x)))
        _ = equivariantChowEval F i hF a x := hp3 (equivariantChowEval F i hF a x)
    exact ⟨p, h1, h2, h3⟩
  · have hAempty : A = ∅ := by
      ext s
      constructor
      · intro hs
        have hL : Nonempty (GeometricPoint (L s).locus.toStackOver.X) := (hA s).mp hs
        have hincl : StackInGroupoids.Hom (L s).locus.toStackOver.X F.toStackOver.X := by
          let i0 := (L s).locus
          exact (coherentActionUnderlyingMap Tgrp i0.stack i0.action F.stack F.action
            (L s).inclusion).left
        exact (hF (nonempty_geometricPoint_of_hom hincl hL)).elim
      · intro hs
        exact absurd hs (by simp)
    refine ⟨fun _ => 0, ?_, ?_, ?_⟩
    · intro s hs
      exact absurd hs (by rw [hAempty]; simp)
    · intro s hs
      exact absurd hs (by rw [hAempty]; simp)
    · intro x
      rw [hAempty, Finset.sum_empty]
      exact (equivariantChowGroup_subsingleton F i hF).allEq 0 x

end HodgeAtoms.Stack
