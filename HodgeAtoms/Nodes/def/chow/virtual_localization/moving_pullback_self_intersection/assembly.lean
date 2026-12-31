module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_total_pullback_public.conormalSurjectionTotalPullback
import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap.api
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_cap.api
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_total_pullback
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_total_pullback_public.conormalSurjectionTotalPullback.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans DirectSum

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "inc[" Z ", " i "]" => DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Z v) i

section Additive

variable {M₀ M₁ M₂ M₃ N₁ : Type*} [AddCommMonoid M₀] [AddCommMonoid M₁] [AddCommMonoid M₂]
  [AddCommMonoid M₃] [AddCommMonoid N₁] {F₁ F₂ F₃ G₁ G₂ : Type*}
  [FunLike F₂ M₁ M₂] [AddMonoidHomClass F₂ M₁ M₂] [FunLike F₃ M₂ M₃] [AddMonoidHomClass F₃ M₂ M₃]
  [FunLike G₂ N₁ M₃] [AddMonoidHomClass G₂ N₁ M₃]

/-- The points where a composite of three additive maps agrees with a composite of two are closed
under addition. -/
theorem comp_eq_comp_add [FunLike F₁ M₀ M₁] [AddMonoidHomClass F₁ M₀ M₁] [FunLike G₁ M₀ N₁]
    [AddMonoidHomClass G₁ M₀ N₁] (f₁ : F₁) (f₂ : F₂) (f₃ : F₃) (g₁ : G₁) (g₂ : G₂) {x y : M₀}
    (hx : f₃ (f₂ (f₁ x)) = g₂ (g₁ x)) (hy : f₃ (f₂ (f₁ y)) = g₂ (g₁ y)) :
    f₃ (f₂ (f₁ (x + y))) = g₂ (g₁ (x + y)) := by
  simp only [map_add, hx, hy]

/-- A composite of three additive maps on a direct sum agrees with a composite of two as soon as
they agree on each summand. -/
theorem directSum_comp_eq_comp {J : Type*} [DecidableEq J] {R : Type*} [Semiring R] {A : J → Type*}
    [∀ i, AddCommMonoid (A i)] [∀ i, Module R (A i)] [FunLike F₁ (⨁ i, A i) M₁]
    [AddMonoidHomClass F₁ (⨁ i, A i) M₁] [FunLike G₁ (⨁ i, A i) N₁]
    [AddMonoidHomClass G₁ (⨁ i, A i) N₁] (f₁ : F₁) (f₂ : F₂) (f₃ : F₃) (g₁ : G₁) (g₂ : G₂)
    (h : ∀ i (y : A i), f₃ (f₂ (f₁ (DirectSum.lof R J A i y))) =
      g₂ (g₁ (DirectSum.lof R J A i y))) (x : ⨁ i, A i) : f₃ (f₂ (f₁ x)) = g₂ (g₁ x) := by
  refine DirectSum.induction_on x ?_ (fun i y => h i y) (fun x y hx hy =>
    comp_eq_comp_add f₁ f₂ f₃ g₁ g₂ hx hy)
  simp only [map_zero]

end Additive

/-- The value of a finite sum of linear maps in which all terms but one vanish on `x`. -/
theorem finsum_linearMap_apply_eq_single {A B : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] (f : ℕ → A →ₗ[ℚ] B) (hf : (Function.support f).Finite) (s : ℕ)
    (x : A) (h : ∀ t, t ≠ s → f t x = 0) : (∑ᶠ t, f t) x = f s x :=
  (LinearMap.congr_fun (finsum_eq_sum f hf) x).trans
    (((LinearMap.sum_apply _ _ _).trans (finsum_eq_sum_of_support_subset (fun t => f t x)
      (s := hf.toFinset) (fun t ht => hf.mem_toFinset.mpr
        fun h0 => ht (LinearMap.congr_fun h0 x))).symm).trans (finsum_eq_single _ s h))

/-- The total pullback of a class pushed forward from the locus of rank `s` only sees the term of
rank `s`. -/
theorem conormalSurjectionTotalPullback_push_lof {F X : AffineEquivariantDMStack k r}
    (i : F.action.action ⟶ X.action.action)
    (hi : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i).left)
    (hiProp : IsProperMorphismDMStacks F.isDM X.isDM
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i))
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X}
    (q : StackConormalSurjection (equivariantQuotientMap F X i) N) (s : ℕ) (v : ℤ)
    (y : EquivariantChowGroup (equivariantRankLocus F N s).locus v) :
    conormalSurjectionTotalPullback i hi q
        (inc[X, v] (equivariantChowPushforward F X i hiProp v
          (equivariantChowPushforward (equivariantRankLocus F N s).locus F
            (equivariantRankLocus F N s).inclusion (equivariantRankLocus F N s).proper v y))) =
      inc[F, v - (s : ℤ)] (equivariantChowPushforward (equivariantRankLocus F N s).locus F
        (equivariantRankLocus F N s).inclusion (equivariantRankLocus F N s).proper (v - (s : ℤ))
        (conormalSurjectionRankPullback i hi q s v (equivariantChowPushforward F X i hiProp v
          (equivariantChowPushforward (equivariantRankLocus F N s).locus F
            (equivariantRankLocus F N s).inclusion (equivariantRankLocus F N s).proper v y)))) := by
  refine (conormalSurjectionTotalPullback_lof i hi q v _).trans
    (finsum_linearMap_apply_eq_single _ ?_ s _ fun t hts => ?_)
  · refine (equivariantRankLocus_finite F N).subset fun t ht => ?_
    by_contra hne
    have := equivariantChowGroup_subsingleton (equivariantRankLocus F N t).locus (v - (t : ℤ)) hne
    refine ht (LinearMap.ext fun x => ?_)
    have h0 : conormalSurjectionRankPullback i hi q t v x = 0 := Subsingleton.elim _ _
    exact (congrArg (fun z => inc[F, v - (t : ℤ)] (equivariantChowPushforward _ F _
      (equivariantRankLocus F N t).proper (v - (t : ℤ)) z)) h0).trans
        ((congrArg _ (map_zero _)).trans (map_zero _))
  · exact (congrArg (fun z => inc[F, v - (t : ℤ)] (equivariantChowPushforward _ F _
      (equivariantRankLocus F N t).proper (v - (t : ℤ)) z))
        (conormalSurjectionRankPullback_push_eq_zero_of_ne i hi hiProp q hts v y)).trans
          ((congrArg _ (map_zero _)).trans (map_zero _))

/-- The localized self-intersection formula follows from its unlocalized form on each locus of
constant rank: if on the locus of rank `s` the pullback of a class pushed forward to `X` is the cap
with `c_s`, then the localized pullback of `i_* a` is the rankwise top Chern cap of `a`. -/
theorem localizedConormalSurjectionPullback_push_of_rank {F X : AffineEquivariantDMStack k r}
    (i : F.action.action ⟶ X.action.action)
    (hi : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i).left)
    (hiProp : IsProperMorphismDMStacks F.isDM X.isDM
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i))
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X}
    (q : StackConormalSurjection (equivariantQuotientMap F X i) N)
    (hrank : ∀ (s : ℕ) (v : ℤ) (y : EquivariantChowGroup (equivariantRankLocus F N s).locus v),
      let L := equivariantRankLocus F N s
      let c := equivariantChowChernClass L.locus
        (stackFiniteLocallyFree_pullback (equivariantQuotientMap L.locus F L.inclusion) N) s
      inc[L.locus, v - (s : ℤ)] (conormalSurjectionRankPullback i hi q s v
          (equivariantChowPushforward F X i hiProp v
            (equivariantChowPushforward L.locus F L.inclusion L.proper v y))) =
        equivariantOpCap L.locus
          ⟨c.val, equivariantOperationalChowClass_mem_ring L.locus (s : ℤ) c⟩ (inc[L.locus, v] y))
    (a : LocalizedEquivariantChow F) :
    localizedConormalSurjectionPullback i hi q
        (localizedEquivariantChowPushforward F X i hiProp a) =
      localizedRankwiseTopChernCap F N a := by
  have key : ∀ (s : ℕ) (x : equivariantChowTotalModule (equivariantRankLocus F N s).locus),
      let L := equivariantRankLocus F N s
      let c := equivariantChowChernClass L.locus
        (stackFiniteLocallyFree_pullback (equivariantQuotientMap L.locus F L.inclusion) N) s
      conormalSurjectionTotalPullback i hi q
          (equivariantChowTotalMap F X id (equivariantChowPushforward F X i hiProp)
            (equivariantChowTotalMap L.locus F id
              (equivariantChowPushforward L.locus F L.inclusion L.proper) x)) =
        equivariantChowTotalMap L.locus F id
          (equivariantChowPushforward L.locus F L.inclusion L.proper)
          (equivariantOpCap L.locus
            ⟨c.val, equivariantOperationalChowClass_mem_ring L.locus (s : ℤ) c⟩ x) := by
    intro s x L c
    refine directSum_comp_eq_comp (R := ℚ)
      (equivariantChowTotalMap L.locus F id
        (equivariantChowPushforward L.locus F L.inclusion L.proper))
      (equivariantChowTotalMap F X id (equivariantChowPushforward F X i hiProp))
      (conormalSurjectionTotalPullback i hi q)
      (equivariantOpCap L.locus
        ⟨c.val, equivariantOperationalChowClass_mem_ring L.locus (s : ℤ) c⟩)
      (equivariantChowTotalMap L.locus F id
        (equivariantChowPushforward L.locus F L.inclusion L.proper)) (fun v y => ?_) x
    · have e₁ := equivariantChowTotalMap_lof L.locus F id
        (equivariantChowPushforward L.locus F L.inclusion L.proper) v y
      have e₂ := equivariantChowTotalMap_lof F X id (equivariantChowPushforward F X i hiProp) v
        (equivariantChowPushforward L.locus F L.inclusion L.proper v y)
      have e₃ := conormalSurjectionTotalPullback_push_lof i hi hiProp q s v y
      have e₄ := equivariantChowTotalMap_lof L.locus F id
        (equivariantChowPushforward L.locus F L.inclusion L.proper) (v - (s : ℤ))
        (conormalSurjectionRankPullback i hi q s v (equivariantChowPushforward F X i hiProp v
          (equivariantChowPushforward L.locus F L.inclusion L.proper v y)))
      exact (congrArg (fun z => conormalSurjectionTotalPullback i hi q
          (equivariantChowTotalMap F X id (equivariantChowPushforward F X i hiProp) z)) e₁).trans
        ((congrArg (conormalSurjectionTotalPullback i hi q) e₂).trans
          (e₃.trans (e₄.symm.trans (congrArg _ (hrank s v y)))))
  obtain ⟨z, rfl⟩ := (localizedRankLocusChowDecomposition F N).2 a
  have rank : ∀ (s : ℕ) (m : LocalizedEquivariantChow (equivariantRankLocus F N s).locus),
      localizedConormalSurjectionPullback i hi q (localizedEquivariantChowPushforward F X i hiProp
        (localizedEquivariantChowPushforward (equivariantRankLocus F N s).locus F
          (equivariantRankLocus F N s).inclusion (equivariantRankLocus F N s).proper m)) =
        localizedEquivariantChowPushforward (equivariantRankLocus F N s).locus F
          (equivariantRankLocus F N s).inclusion (equivariantRankLocus F N s).proper
          (localizedEquivariantChernCap (equivariantRankLocus F N s).locus
            (stackFiniteLocallyFree_pullback (equivariantQuotientMap
              (equivariantRankLocus F N s).locus F (equivariantRankLocus F N s).inclusion) N) s m) :=
    fun s m => by
      induction m using LocalizedEquivariantChow.inductionOn with
      | tmul b x =>
        refine (congrArg (fun z => localizedConormalSurjectionPullback i hi q
          (localizedEquivariantChowPushforward F X i hiProp z))
            (localizedEquivariantChowPushforward_tmul _ F _ _ b x)).trans ?_
        refine (congrArg (localizedConormalSurjectionPullback i hi q)
          (localizedEquivariantChowPushforward_tmul F X i hiProp b _)).trans ?_
        refine (localizedConormalSurjectionPullback_tmul i hi q b _).trans ?_
        refine (congrArg (LocalizedEquivariantChow.tmul F b) (key s x)).trans ?_
        refine (localizedEquivariantChowPushforward_tmul _ F _ _ b _).symm.trans ?_
        exact congrArg _ ((LinearMap.congr_fun (localizedEquivariantChernCap_eq _ _ s) _).trans
          (localizedEquivariantChowCap_tmul _ _ b x)).symm
      | add x y hx hy => exact comp_eq_comp_add _ _ _ _ _ hx hy
  refine directSum_comp_eq_comp (R := Localization (equivariantChowDenominators.{u} r))
    (DirectSum.toModule (Localization (equivariantChowDenominators.{u} r)) ℕ
      (LocalizedEquivariantChow F) (fun s => localizedEquivariantChowPushforward
        (equivariantRankLocus F N s).locus F (equivariantRankLocus F N s).inclusion
          (equivariantRankLocus F N s).proper))
    (localizedEquivariantChowPushforward F X i hiProp) (localizedConormalSurjectionPullback i hi q)
    (DirectSum.toModule (Localization (equivariantChowDenominators.{u} r)) ℕ
      (LocalizedEquivariantChow F) (fun s => localizedEquivariantChowPushforward
        (equivariantRankLocus F N s).locus F (equivariantRankLocus F N s).inclusion
          (equivariantRankLocus F N s).proper))
    (localizedRankwiseTopChernCap F N) (fun s m => ?_) z
  · have hs := DirectSum.toModule_lof (Localization (equivariantChowDenominators.{u} r))
      (φ := fun s => localizedEquivariantChowPushforward (equivariantRankLocus F N s).locus F
        (equivariantRankLocus F N s).inclusion (equivariantRankLocus F N s).proper) s m
    refine (congrArg (fun z => localizedConormalSurjectionPullback i hi q
      (localizedEquivariantChowPushforward F X i hiProp z)) hs).trans
        (Eq.trans ?_ (congrArg (localizedRankwiseTopChernCap F N) hs).symm)
    refine Eq.trans ?_ (localizedRankwiseTopChernCap_push F N s m).symm
    exact rank s m

end HodgeAtoms.Stack
