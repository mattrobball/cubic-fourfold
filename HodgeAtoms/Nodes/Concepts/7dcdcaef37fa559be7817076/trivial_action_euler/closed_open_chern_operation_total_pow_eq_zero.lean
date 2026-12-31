module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.twist_iter
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_sequence
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp_zero
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part3_c_proper_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.chern_flat_pullback

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- General step of the Chern-operation power argument. Let `P` be flat and proper over `X`,
`H ⊆ P` a closed substack with open complement `U`, and `q : P → X` flat of pure relative
dimension `r`. Suppose the flat pullback `CH(X) → CH(U)` is surjective in every degree, that
`c_j(B)^k = 0` on the rational Chow groups of `X`, and that `c_j(q^*B|_H)^k = 0` on the rational
Chow groups of `H`. Then `c_j(q^*B)^k = 0` on the rational Chow groups of `P`, with the same
`k`. A class on `P` is split as `q^*a + i_*b` along `H` (the open-complement surjectivity
hypothesis plus the localization sequence), and each summand is killed by the flat-pullback
formula or by the projection formula. -/
@[blueprint "HodgeAtoms.Stack.closedOpen_chernOperationTotal_pow_eq_zero"]
theorem closedOpen_chernOperationTotal_pow_eq_zero
    {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (hX : IsSeparatedDMFiniteType X)
    (P : StackOver (Spec (CommRingCat.of K))) (hP : IsSeparatedDMFiniteType P)
    (q : StackOver.Hom P X)
    (hqflat : IsFlatMorphismDMStacks q.left)
    (r : ℕ) (hqpure : IsPureRelativeDimensionDMStacks q.left r)
    (_hqproper : IsProperMorphismDMStacks hP hX q)
    (B : StackFiniteLocallyFreeModule X.X) (d : ℕ)
    (hB : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (B.pullback x).rank t = d)
    (j : ℕ) (k : ℕ)
    (hXnil : chernOperationTotal X hX B d hB j ^ k = 0)
    (H : ClosedSubstack P.X)
    (hH : IsSeparatedDMFiniteType (H.toStackOver P))
    (hU : IsSeparatedDMFiniteType (H.openComplement P).1)
    (huFlat : IsFlatMorphismDMStacks ((H.openComplement P).2.left ≫ q.left))
    (huDim : IsPureRelativeDimensionDMStacks ((H.openComplement P).2.left ≫ q.left) r)
    (hsurj : let uX : StackOver.Hom (H.openComplement P).1 X :=
               Over.homMk ((H.openComplement P).2.left ≫ q.left)
                 (by rw [Category.assoc, Over.w q, Over.w (H.openComplement P).2])
               ∀ (k' : ℤ) (y : rationalChowGroup (H.openComplement P).1.X
                 (k' + (r : ℤ))),
               ∃ a : rationalChowGroup X.X k',
                 rationalChowFlatPullback hU hX uX huFlat r huDim k' a = y)
    (hHnil : chernOperationTotal (H.toStackOver P) hH
      (stackFiniteLocallyFree_pullback (H.inclusionOver P).left
        (stackFiniteLocallyFree_pullback q.left B)) d
      (fun x t => hB
        ((Pseudofunctor.CoGrothendieck.map q.left).obj
          ((Pseudofunctor.CoGrothendieck.map (H.inclusionOver P).left).obj x)) t) j ^ k = 0) :
    chernOperationTotal P hP (stackFiniteLocallyFree_pullback q.left B) d
      (fun x t => hB ((Pseudofunctor.CoGrothendieck.map q.left).obj x) t) j ^ k = 0 := by
  classical
  set Bq : StackFiniteLocallyFreeModule P.X :=
    stackFiniteLocallyFree_pullback q.left B with hBqdef
  have hBq : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (Bq.pullback x).rank t = d :=
    fun x t => hB ((Pseudofunctor.CoGrothendieck.map q.left).obj x) t
  set Bi : StackFiniteLocallyFreeModule (H.toStackOver P).X :=
    stackFiniteLocallyFree_pullback (H.inclusionOver P).left Bq with hBidef
  have hBi : ∀ (x : (H.toStackOver P).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (Bi.pullback x).rank t = d :=
    fun x t => hBq ((Pseudofunctor.CoGrothendieck.map (H.inclusionOver P).left).obj x) t
  have hX0 : (chernOperationTotal X hX B d hB j) ^ k = 0 := hXnil
  have hH0 : (chernOperationTotal (H.toStackOver P) hH Bi d hBi j) ^ k = 0 := hHnil
  have hPtriple : IsDeligneMumford P.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack P ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P := hP
  obtain ⟨_hZloc, _hUloc, hi, hj, hjdim, _hrep, _hexact⟩ :=
    chowLocalizationSequence P H hPtriple
  apply DirectSum.linearMap_ext ℚ
  intro m
  apply LinearMap.ext
  intro γ
  obtain ⟨k', rfl⟩ : ∃ k' : ℤ, m = k' + (r : ℤ) := ⟨m - (r : ℤ), by ring⟩
  change ((chernOperationTotal P hP Bq d hBq j) ^ k)
      (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup P.X d) (k' + (r : ℤ)) γ) = 0
  -- The flat-pullback surjectivity hypothesis, together with the composition law,
  -- makes the restriction of `γ` to the open complement a flat pullback from `X`.
  have i0 : (k' + (r : ℤ)) + ((0:ℕ):ℤ) = k' + (r : ℤ) := by omega
  obtain ⟨a, ha⟩ := hsurj k'
    (rationalChowReindex (X := (H.openComplement P).1.X) i0
      (rationalChowFlatPullback hU hP (H.openComplement P).2 hj 0 hjdim
        (k' + (r : ℤ)) γ))
  obtain ⟨hfg, hfgd, hcomp⟩ :=
    rationalChowFlatPullback_comp_zero hU hP hX (H.openComplement P).2 q hj hqflat r hjdim
      hqpure
  have hqaU : rationalChowReindex (X := (H.openComplement P).1.X)
      (show (k' + (r : ℤ)) + ((0:ℕ):ℤ) = k' + (r : ℤ) by omega)
      (rationalChowFlatPullback hU hP (H.openComplement P).2 hj 0 hjdim
        (k' + (r : ℤ))
        (rationalChowFlatPullback hP hX q hqflat r hqpure k' a)) =
    rationalChowReindex (X := (H.openComplement P).1.X) i0
      (rationalChowFlatPullback hU hP (H.openComplement P).2 hj 0 hjdim
        (k' + (r : ℤ)) γ) := by
    calc rationalChowReindex (X := (H.openComplement P).1.X)
          (Int.add_zero (k' + (r : ℤ)))
          (rationalChowFlatPullback hU hP (H.openComplement P).2 hj 0 hjdim
            (k' + (r : ℤ))
            (rationalChowFlatPullback hP hX q hqflat r hqpure k' a))
        = rationalChowFlatPullback hU hX
            (Over.homMk ((H.openComplement P).2.left ≫ q.left)
              (by rw [Category.assoc, Over.w q, Over.w (H.openComplement P).2]))
            hfg r hfgd k' a := (hcomp k' a).symm
      _ = rationalChowFlatPullback hU hX
            (Over.homMk ((H.openComplement P).2.left ≫ q.left)
              (by rw [Category.assoc, Over.w q, Over.w (H.openComplement P).2]))
            huFlat r huDim k' a := rfl
      _ = rationalChowReindex (X := (H.openComplement P).1.X) i0
            (rationalChowFlatPullback hU hP (H.openComplement P).2 hj 0 hjdim
              (k' + (r : ℤ)) γ) := ha
  -- the difference class restricts to zero on the open complement
  have hdiff : rationalChowFlatPullback hU hP (H.openComplement P).2 hj 0 hjdim
      (k' + (r : ℤ))
      (γ - rationalChowFlatPullback hP hX q hqflat r hqpure k' a) = 0 := by
    have reindex_inj : ∀ {Y : StackInGroupoids.{u}} {m₀ n₀ : ℤ} (h : m₀ = n₀)
        (x y : rationalChowGroup Y m₀),
        rationalChowReindex (X := Y) h x = rationalChowReindex (X := Y) h y → x = y := by
      intro Y m₀ n₀ h x y hxy
      subst h
      simpa [rationalChowReindex] using hxy
    apply reindex_inj i0
    simp only [map_sub, map_zero]
    have hqaU' : rationalChowReindex (X := (H.openComplement P).1.X) i0
        (rationalChowFlatPullback hU hP (H.openComplement P).2 hj 0 hjdim
          (k' + (r : ℤ))
          (rationalChowFlatPullback hP hX q hqflat r hqpure k' a)) =
      rationalChowReindex (X := (H.openComplement P).1.X) i0
        (rationalChowFlatPullback hU hP (H.openComplement P).2 hj 0 hjdim
          (k' + (r : ℤ)) γ) := hqaU
    rw [hqaU', sub_self]
  obtain ⟨b, hb⟩ :=
    exists_chowProperPushforward_of_openComplement_eq_zero P H hPtriple hH hU hi hj hjdim
      (k' + (r : ℤ))
      (γ - rationalChowFlatPullback hP hX q hqflat r hqpure k' a) hdiff
  have hγ : γ =
      chowProperPushforward K (k' + (r : ℤ)) hH hP (H.inclusionOver P) hi b +
        rationalChowFlatPullback hP hX q hqflat r hqpure k' a :=
    sub_eq_iff_eq_add.mp hb.symm
  -- Transport identities for casts across the three operations.
  have hpull_cast : ∀ {s s' : ℤ} (h : s = s') (z : rationalChowGroup X.X s),
      rationalChowFlatPullback hP hX q hqflat r hqpure s'
          (rationalChowReindex (X := X.X) h z) =
        rationalChowReindex (X := P.X) (congrArg (fun v => v + (r : ℤ)) h)
          (rationalChowFlatPullback hP hX q hqflat r hqpure s z) := by
    intro s s' h z
    subst h
    rw [rationalChowReindex_rfl, rationalChowReindex_rfl]
  have hpush_cast : ∀ {s s' : ℤ} (h : s = s')
      (z : rationalChowGroup (H.toStackOver P).X s),
      chowProperPushforward K s' hH hP (H.inclusionOver P) hi
          (rationalChowReindex (X := (H.toStackOver P).X) h z) =
        rationalChowReindex (X := P.X) h
          (chowProperPushforward K s hH hP (H.inclusionOver P) hi z) := by
    intro s s' h z
    subst h
    rw [rationalChowReindex_rfl, rationalChowReindex_rfl]
  -- The iterated action, uniform in the number of steps.
  have hkey : ∀ (t : ℕ),
      ∃ (A : rationalChowGroup X.X (k' - t * (j : ℤ)))
        (B' : rationalChowGroup (H.toStackOver P).X ((k' + (r : ℤ)) - t * (j : ℤ))),
        ((chernOperationTotal X hX B d hB j) ^ t)
            (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X.X d) k' a) =
          DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X.X d) (k' - t * (j : ℤ)) A ∧
        ((chernOperationTotal (H.toStackOver P) hH Bi d hBi j) ^ t)
            (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup (H.toStackOver P).X d)
              (k' + (r : ℤ)) b) =
          DirectSum.lof ℚ ℤ (fun d => rationalChowGroup (H.toStackOver P).X d)
            ((k' + (r : ℤ)) - t * (j : ℤ)) B' ∧
        ((chernOperationTotal P hP Bq d hBq j) ^ t)
            (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup P.X d) (k' + (r : ℤ)) γ) =
          DirectSum.lof ℚ ℤ (fun d => rationalChowGroup P.X d)
            ((k' + (r : ℤ)) - t * (j : ℤ))
            (rationalChowReindex (X := P.X)
                (show k' - t * (j : ℤ) + (r : ℤ) = (k' + (r : ℤ)) - t * (j : ℤ) by
                  ring)
                (rationalChowFlatPullback hP hX q hqflat r hqpure (k' - t * (j : ℤ)) A)
              + chowProperPushforward K ((k' + (r : ℤ)) - t * (j : ℤ)) hH hP
                  (H.inclusionOver P) hi B') := by
    intro t
    induction t with
    | zero =>
        refine ⟨rationalChowReindex (X := X.X) (show k' = k' - (0 : ℕ) * (j : ℤ) by omega) a,
          rationalChowReindex (X := (H.toStackOver P).X)
            (show k' + (r : ℤ) = (k' + (r : ℤ)) - (0 : ℕ) * (j : ℤ) by omega) b, ?_, ?_, ?_⟩
        · rw [pow_zero, one_apply_eq_self]
          exact (lof_cast_rationalChowGroup (show k' = k' - (0 : ℕ) * (j : ℤ) by omega) a).symm
        · rw [pow_zero, one_apply_eq_self]
          exact (lof_cast_rationalChowGroup (show k' + (r : ℤ) = (k' + (r : ℤ)) -
            (0 : ℕ) * (j : ℤ) by omega) b).symm
        · rw [pow_zero, one_apply_eq_self, hγ, map_add, map_add]
          have e1 : k' = k' - (0 : ℕ) * (j : ℤ) := by omega
          have e2 : k' + (r : ℤ) = (k' + (r : ℤ)) - (0 : ℕ) * (j : ℤ) := by
            simp [zero_mul, sub_zero]
          rw [hpull_cast e1 a,
            hpush_cast e2 b,
            rationalChowReindex_trans]
          rw [rationalChowReindex_apply, rationalChowReindex_apply]
          rw [lof_cast_rationalChowGroup, lof_cast_rationalChowGroup]
          all_goals first
            | exact (e2 : k' + (r : ℤ) = (k' + (r : ℤ)) - (0 : ℕ) * (j : ℤ))
            | exact add_comm _ _
    | succ t ih =>
        obtain ⟨A, B', hA, hB', hC⟩ := ih
        have heqA : (k' - t * (j : ℤ)) - (j : ℤ) = k' - (t + 1 : ℕ) * (j : ℤ) := by
          push_cast; ring
        have heqB : (k' + (r : ℤ)) - t * (j : ℤ) - (j : ℤ) =
            (k' + (r : ℤ)) - (t + 1 : ℕ) * (j : ℤ) := by
          push_cast; ring
        have heqS : k' - t * (j : ℤ) + (r : ℤ) = (k' + (r : ℤ)) - t * (j : ℤ) := by
          ring
        have heqS' : k' - (t + 1 : ℕ) * (j : ℤ) + (r : ℤ) =
            (k' + (r : ℤ)) - (t + 1 : ℕ) * (j : ℤ) := by
          push_cast; ring
        refine ⟨rationalChowReindex (X := X.X) heqA
            (chernOperationsDMStacks X hX B d hB j (k' - t * (j : ℤ)) A),
          rationalChowReindex (X := (H.toStackOver P).X) heqB
            (chernOperationsDMStacks (H.toStackOver P) hH Bi d hBi j
              ((k' + (r : ℤ)) - t * (j : ℤ)) B'), ?_, ?_, ?_⟩
        · rw [pow_succ', mul_apply_eq_comp, hA]
          rw [chernOperationTotal_lof X hX B d hB j (k' - t * (j : ℤ)) A]
          rw [rationalChowReindex_apply heqA]
          exact (lof_cast_rationalChowGroup heqA
            (chernOperationsDMStacks X hX B d hB j (k' - t * (j : ℤ)) A)).symm
        · rw [pow_succ', mul_apply_eq_comp, hB']
          rw [chernOperationTotal_lof (H.toStackOver P) hH Bi d hBi j
            ((k' + (r : ℤ)) - t * (j : ℤ)) B']
          rw [rationalChowReindex_apply heqB]
          exact (lof_cast_rationalChowGroup heqB
            (chernOperationsDMStacks (H.toStackOver P) hH Bi d hBi j
              ((k' + (r : ℤ)) - t * (j : ℤ)) B')).symm
        · -- The iterate decomposes into the flat-pullback part and the pushforward part.
          have hM : k' + (r : ℤ) - t * (j : ℤ) - (j : ℤ) =
              (k' + (r : ℤ)) - (t + 1 : ℕ) * (j : ℤ) := by
            push_cast
            ring
          rw [pow_succ', mul_apply_eq_comp, hC, map_add, map_add, map_add]
          rw [chernOperationTotal_lof P hP Bq d hBq j (k' + (r : ℤ) - t * (j : ℤ))
              (rationalChowReindex heqS
                (rationalChowFlatPullback hP hX q hqflat r hqpure (k' - t * (j : ℤ)) A)),
            chernOperationTotal_lof P hP Bq d hBq j (k' + (r : ℤ) - t * (j : ℤ))
              (chowProperPushforward K (k' + (r : ℤ) - t * (j : ℤ)) hH hP
                (H.inclusionOver P) hi B')]
          rw [← lof_cast_rationalChowGroup hM, ← lof_cast_rationalChowGroup hM]
          rw [← rationalChowReindex_apply, ← rationalChowReindex_apply]
          -- Element-level equality; the two summands are matched separately.
          have hT1 : rationalChowReindex (X := P.X) hM
                (chernOperationsDMStacks P hP Bq d hBq j (k' + (r : ℤ) - t * (j : ℤ))
                  (rationalChowReindex heqS
                    (rationalChowFlatPullback hP hX q hqflat r hqpure (k' - t * (j : ℤ)) A))) =
              rationalChowReindex (X := P.X) heqS'
                (rationalChowFlatPullback hP hX q hqflat r hqpure
                  (k' - (t + 1 : ℕ) * (j : ℤ))
                  (rationalChowReindex (X := X.X) heqA
                    (chernOperationsDMStacks X hX B d hB j (k' - t * (j : ℤ)) A))) := by
            set flatA := rationalChowFlatPullback hP hX q hqflat r hqpure
              (k' - t * (j : ℤ)) A
            set B1 := chernOperationsDMStacks X hX B d hB j (k' - t * (j : ℤ)) A
            have hcu1 := chernOperationsDMStacks_rationalChowReindex P hP Bq d hBq j heqS flatA
            have hcu2 := chernOperationsDMStacks_flatPullback X P hX hP q r hqflat hqpure
              B d hB hBq (k' - t * (j : ℤ)) j A
            have hcast : rationalChowReindex (X := P.X)
                  (show k' - t * (j : ℤ) - (j : ℤ) + (r : ℤ) =
                    k' - t * (j : ℤ) + (r : ℤ) - (j : ℤ) by omega)
                  (rationalChowFlatPullback hP hX q hqflat r hqpure
                    (k' - t * (j : ℤ) - (j : ℤ)) B1) =
                cast (congrArg (rationalChowGroup P.X)
                  (show k' - t * (j : ℤ) - (j : ℤ) + (r : ℤ) =
                    k' - t * (j : ℤ) + (r : ℤ) - (j : ℤ) by omega))
                  (rationalChowFlatPullback hP hX q hqflat r hqpure
                    (k' - t * (j : ℤ) - (j : ℤ)) B1) :=
              rationalChowReindex_apply _ _
            have hcu2' : chernOperationsDMStacks P hP Bq d hBq j
                  (k' - t * (j : ℤ) + (r : ℤ)) flatA =
                rationalChowReindex (X := P.X)
                  (show k' - t * (j : ℤ) - (j : ℤ) + (r : ℤ) =
                    k' - t * (j : ℤ) + (r : ℤ) - (j : ℤ) by omega)
                  (rationalChowFlatPullback hP hX q hqflat r hqpure
                    (k' - t * (j : ℤ) - (j : ℤ)) B1) := by
              rw [hcast]
              exact hcu2.symm
            rw [hcu1, hcu2', rationalChowReindex_trans, rationalChowReindex_trans]
            have hrhs : rationalChowReindex (X := P.X) heqS'
                  (rationalChowFlatPullback hP hX q hqflat r hqpure
                    (k' - (t + 1 : ℕ) * (j : ℤ))
                    (rationalChowReindex (X := X.X) heqA B1)) =
                rationalChowReindex (X := P.X)
                  ((congrArg (fun v => v + (r : ℤ)) heqA).trans heqS')
                  (rationalChowFlatPullback hP hX q hqflat r hqpure
                    (k' - t * (j : ℤ) - (j : ℤ)) B1) := by
              rw [hpull_cast heqA B1, rationalChowReindex_trans]
            rw [hrhs]
          have hT2 : rationalChowReindex (X := P.X) hM
                (chernOperationsDMStacks P hP Bq d hBq j (k' + (r : ℤ) - t * (j : ℤ))
                  (chowProperPushforward K (k' + (r : ℤ) - t * (j : ℤ)) hH hP
                    (H.inclusionOver P) hi B')) =
              chowProperPushforward K ((k' + (r : ℤ)) - (t + 1 : ℕ) * (j : ℤ)) hH hP
                (H.inclusionOver P) hi
                (rationalChowReindex (X := (H.toStackOver P).X) heqB
                  (chernOperationsDMStacks (H.toStackOver P) hH Bi d hBi j
                    ((k' + (r : ℤ)) - t * (j : ℤ)) B')) := by
            set z := chernOperationsDMStacks (H.toStackOver P) hH Bi d hBi j
              ((k' + (r : ℤ)) - t * (j : ℤ)) B'
            have hprop := chernOperationsPart3CProperPushforward (Y := P) hP Bq d hBq
              (k' + (r : ℤ) - t * (j : ℤ)) j
              (H.toStackOver P) hH (H.inclusionOver P) hi B'
            dsimp only at hprop
            rw [← hprop]
            exact (hpush_cast hM z).symm
          rw [hT1, hT2]
          all_goals assumption
  obtain ⟨A, B', hA, hB', hC⟩ := hkey k
  rw [hX0] at hA
  rw [hH0] at hB'
  have hA0 : A = 0 := by
    have h1 := lof_rationalChowGroup_injective (X := X.X) (k' - k * (j : ℤ))
    apply h1
    rw [← hA, LinearMap.zero_apply, map_zero]
  have hB0 : B' = 0 := by
    have h1 := lof_rationalChowGroup_injective (X := (H.toStackOver P).X)
      ((k' + (r : ℤ)) - k * (j : ℤ))
    apply h1
    rw [← hB', LinearMap.zero_apply, map_zero]
  rw [hC, hA0, hB0, map_zero, map_zero, map_zero, add_zero, map_zero]

end HodgeAtoms.Stack
