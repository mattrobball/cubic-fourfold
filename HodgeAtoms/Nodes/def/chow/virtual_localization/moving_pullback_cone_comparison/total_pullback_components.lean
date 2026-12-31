module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_total_pullback_public.conormalSurjectionTotalPullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus
public import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.quotient_partition
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_total_pullback
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_total_pullback_public.conormalSurjectionTotalPullback.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.total_pullback_components.rank_restriction
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.total_pullback_components.rank_restriction_zero
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stack_connected_component_chow_decomposition.api

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans DirectSum

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {k : Type} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "inc[" Z ", " i "]" => DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Z v) i

/-- A finite sum over ranks of linear maps, each a sum over components that only sees the
components of that rank, is a sum over components. -/
theorem finsum_linearMap_apply_eq_sum_of_rank {A B C : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] (f : ℕ → A →ₗ[ℚ] B) (hf : (Function.support f).Finite)
    (I : Finset C) (s : C → ℕ) (x : A) (g : ℕ → C → B)
    (hg : ∀ n, f n x = ∑ c ∈ I, g n c) (h0 : ∀ n c, s c ≠ n → g n c = 0) :
    (∑ᶠ n, f n) x = ∑ c ∈ I, g (s c) c := by
  classical
  have hS : Function.support f ⊆ ((hf.toFinset ∪ I.image s : Finset ℕ) : Set ℕ) := fun n hn => by
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Set.Finite.mem_toFinset]
    exact Or.inl hn
  rw [finsum_eq_sum_of_support_subset f hS, LinearMap.sum_apply]
  simp only [hg]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c hc => Finset.sum_eq_single (s c) (fun n _ hn => h0 n c hn.symm)
    fun hn => absurd (Finset.mem_union_right _ (Finset.mem_image_of_mem s hc)) hn

/-- The total pullback given by a conormal surjection is the sum, over the connected components
of its source, of the constant-rank pullbacks given by the restricted surjections. -/
theorem conormalSurjectionTotalPullback_lof_eq_sum_components {F X : AffineEquivariantDMStack k r}
    (i : F.action.action ⟶ X.action.action)
    (hi : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i).left)
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X}
    (q : StackConormalSurjection (equivariantQuotientMap F X i) N)
    (I : Finset (ConnectedComponents (StackPoints F.toStackOver.X))) (hI : ∀ c, c ∈ I)
    (Z : ConnectedComponents (StackPoints F.toStackOver.X) → AffineEquivariantDMStack k r)
    (j : ∀ c, (Z c).action.action ⟶ F.action.action)
    (hj : ∀ c, IsStackConnectedComponentInclusion
      (coherentActionUnderlyingMap Tgrp (Z c).stack (Z c).action F.stack F.action (j c)).left c)
    (hp : ∀ c, IsProperMorphismDMStacks (Z c).isDM F.isDM
      (coherentActionUnderlyingMap Tgrp (Z c).stack (Z c).action F.stack F.action (j c)))
    (s : ConnectedComponents (StackPoints F.toStackOver.X) → ℕ)
    (hs : ∀ c x, ∀ t : x.base, ((stackFiniteLocallyFree_pullback
      (equivariantQuotientMap (Z c) F (j c)) N).pullback x).rank t = s c)
    (q' : ∀ c, StackConormalSurjection (equivariantQuotientMap (Z c) X (j c ≫ i))
      (stackFiniteLocallyFree_pullback (equivariantQuotientMap (Z c) F (j c)) N))
    (hq' : ∀ c, (q' c).IsRestriction (equivariantQuotientMap (Z c) F (j c)) q)
    (v : ℤ) (x : EquivariantChowGroup X v) :
    conormalSurjectionTotalPullback i hi q (inc[X, v] x) =
      ∑ c ∈ I, inc[F, v - (s c : ℤ)] (equivariantChowPushforward (Z c) F (j c) (hp c) (v - (s c : ℤ))
        (conormalSurjectionPullback (j c ≫ i)
          (isClosedImmersion_coherentActionUnderlyingMap_comp (j c) i
            (isStackConnectedComponentInclusion_isClosedImmersion (hj c)) hi)
          (q' c) (s c) (hs c) v x)) := by
  classical
  letI : Fintype (ConnectedComponents (StackPoints F.toStackOver.X)) := ⟨I, hI⟩
  let p : ∀ c, EquivariantChowGroup (Z c) (v - (s c : ℤ)) := fun c =>
    conormalSurjectionPullback (j c ≫ i)
      (isClosedImmersion_coherentActionUnderlyingMap_comp (j c) i
        (isStackConnectedComponentInclusion_isClosedImmersion (hj c)) hi)
      (q' c) (s c) (hs c) v x
  -- the class of the component `c`, placed in rank `n`
  let y : ∀ (n : ℕ) (c), EquivariantChowGroup (Z c) (v - (n : ℤ)) := fun n c =>
    if h : s c = n then h ▸ p c else 0
  have hy : ∀ c, y (s c) c = p c := fun c => dif_pos rfl
  have hy0 : ∀ n c, s c ≠ n → y n c = 0 := fun n c h => dif_neg h
  -- the term of rank `n` is the sum over the components of rank `n`
  have hsum : ∀ n : ℕ, equivariantChowPushforward (equivariantRankLocus F N n).locus F
        (equivariantRankLocus F N n).inclusion (equivariantRankLocus F N n).proper (v - (n : ℤ))
        (conormalSurjectionRankPullback i hi q n v x) =
      ∑ c ∈ I, equivariantChowPushforward (Z c) F (j c) (hp c) (v - (n : ℤ)) (y n c) := by
    intro n
    refine equivariantChow_eq_sum_components F Z j hj hp (v - (n : ℤ)) _ (y n) ?_
    intro a c ha b m hm
    by_cases h : s c = n
    · subst h
      rw [hy c]
      exact conormalSurjectionRankPullback_openRestriction i hi q (j c)
        (isStackConnectedComponentInclusion_open (hj c))
        (isStackConnectedComponentInclusion_isClosedImmersion (hj c)) (s c) (hs c) (q' c) (hq' c)
        v x a ha hm
    · rw [hy0 n c h]
      exact equivariantRankLocus_push_openRestriction_eq_zero N (j c) h (hs c) (v - (n : ℤ)) _ a
        ha hm
  refine (conormalSurjectionTotalPullback_lof i hi q v x).trans ?_
  refine (finsum_linearMap_apply_eq_sum_of_rank _ ?_ I s x
    (fun n c => inc[F, v - (n : ℤ)]
      (equivariantChowPushforward (Z c) F (j c) (hp c) (v - (n : ℤ)) (y n c))) ?_ ?_).trans ?_
  · refine (equivariantRankLocus_finite F N).subset fun t ht => ?_
    by_contra hne
    have := equivariantChowGroup_subsingleton (equivariantRankLocus F N t).locus (v - (t : ℤ)) hne
    refine ht (LinearMap.ext fun x => ?_)
    have h0 : conormalSurjectionRankPullback i hi q t v x = 0 := Subsingleton.elim _ _
    exact (congrArg (fun z => inc[F, v - (t : ℤ)] (equivariantChowPushforward _ F _
      (equivariantRankLocus F N t).proper (v - (t : ℤ)) z)) h0).trans
        ((congrArg _ (map_zero _)).trans (map_zero _))
  · intro n
    exact (congrArg (fun z => inc[F, v - (n : ℤ)] z) (hsum n)).trans (map_sum _ _ _)
  · intro n c h
    exact (congrArg (fun z => inc[F, v - (n : ℤ)] (equivariantChowPushforward (Z c) F (j c) (hp c)
      (v - (n : ℤ)) z)) (hy0 n c h)).trans ((congrArg _ (map_zero _)).trans (map_zero _))
  · exact Finset.sum_congr rfl fun c _ => congrArg (fun z => inc[F, v - (s c : ℤ)]
      (equivariantChowPushforward (Z c) F (j c) (hp c) (v - (s c : ℤ)) z)) (hy c)

end HodgeAtoms
