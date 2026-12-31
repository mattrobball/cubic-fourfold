module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.Concepts.character_weight_euler_factor.whitney.transfer
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.comparisons
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.pair_exists
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_operation_rank_bound

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "Quo[" F "]" => stackActionQuotient Tgrp (F).stack (F).action
local notation "Mix[" F ", " a "]" =>
  EdidinGrahamStablePair.mixed a (stackActionQuotientForget Tgrp (F).stack (F).action)
local notation "toQ[" F ", " a "]" =>
  (EdidinGrahamStablePair.toQuotient a (stackActionQuotientForget Tgrp (F).stack (F).action)).left
local notation "cap[" F ", " N ", " s "]" =>
  equivariantOpCap F ⟨(equivariantChowChernClass F N s).val,
    equivariantOperationalChowClass_mem_ring F (Nat.cast s : ℤ) (equivariantChowChernClass F N s)⟩

private theorem apply_transfer_eq_sum {I M N : Type*} [AddCommMonoid M] [Module ℚ M]
    [AddCommMonoid N] [Module ℚ N] {T : M →ₗ[ℚ] N} {c : Module.End ℚ M} {C : Module.End ℚ N}
    {s : Finset I} {c₁ c₂ : I → Module.End ℚ M} {C₁ C₂ : I → Module.End ℚ N} {x : M}
    (h : c = ∑ i ∈ s, c₁ i * c₂ i) (hT : C (T x) = T (c x))
    (hi : ∀ i ∈ s, C₁ i (C₂ i (T x)) = T (c₁ i (c₂ i x))) :
    C (T x) = (∑ i ∈ s, C₁ i * C₂ i) (T x) := by
  rw [hT, h, LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i his => (hi i his).symm

/-- Two endomorphisms of the total equivariant Chow group agree when they agree on transfers from
mixed quotients that stay stable after lowering the degree by a given number. -/
theorem equivariantChowEnd_ext_of_transfer (F : AffineEquivariantDMStack k r) (j : ℕ)
    (f g : Module.End ℚ (DirectSum ℤ fun i => EquivariantChowGroup F i))
    (h : ∀ (v : ℤ) (hF : Nonempty (GeometricPoint F.toStackOver.X))
      (a : EdidinGrahamStablePair (K := k) r v F.toStackOver.chowDimension)
      (_ : F.toStackOver.chowDimension - (v - (j : ℤ)) < (a.codim : ℤ))
      (x : rationalChowGroup (Mix[F, a]).X (v + a.pair.dimension - r)),
      f (stablePairTransfer F hF a (DirectSum.lof ℚ ℤ
        (fun m => rationalChowGroup (Mix[F, a]).X m) _ x)) =
      g (stablePairTransfer F hF a (DirectSum.lof ℚ ℤ
        (fun m => rationalChowGroup (Mix[F, a]).X m) _ x))) : f = g := by
  refine DirectSum.linearMap_ext ℚ fun v => LinearMap.ext fun y => ?_
  by_cases hF : Nonempty (GeometricPoint F.toStackOver.X)
  · obtain ⟨a, ha⟩ := exists_stablePair_both F j v
    have := h v hF a ha (equivariantChowEval F v hF a y)
    rwa [stablePairTransfer_eval] at this
  · have := equivariantChowGroup_subsingleton F v hF
    rw [Subsingleton.elim y 0, map_zero, map_zero]

set_option backward.isDefEq.respectTransparency false in
/-- Equivariant Whitney formula for caps. If on every mixed quotient the small étale modules of
the pulled-back bundles form a short exact sequence, the cap with `c_j` of the middle bundle is
the sum of the composites of the caps with the classes of the outer bundles. -/
theorem equivariantOpCap_chernClass_whitney (F : AffineEquivariantDMStack k r)
    (E' E E'' : StackFiniteLocallyFreeModule (Quo[F]).X) (n' n n'' : ℕ)
    (hE' : ∀ (x : (Quo[F]).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E'.pullback x).rank t = n')
    (hE : ∀ (x : (Quo[F]).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E.pullback x).rank t = n)
    (hE'' : ∀ (x : (Quo[F]).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E''.pullback x).rank t = n'')
    (hS : ∀ (v : ℤ) (a : EdidinGrahamStablePair (K := k) r v F.toStackOver.chowDimension),
      ∃ (f : stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback toQ[F, a] E') ⟶
          stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback toQ[F, a] E))
        (g : stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback toQ[F, a] E) ⟶
          stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback toQ[F, a] E''))
        (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact) (j : ℕ) :
    cap[F, E, j] = ∑ p ∈ Finset.antidiagonal j, cap[F, E', p.1] * cap[F, E'', p.2] := by
  refine equivariantChowEnd_ext_of_transfer F j _ _ fun v hF a ha x => ?_
  obtain ⟨f, g, w, h⟩ := hS v a
  have hM : IsSeparatedDMFiniteType (Mix[F, a]) := (F.comparisons v).mixedDM a
  have hr (N : StackFiniteLocallyFreeModule (Quo[F]).X) (m : ℕ)
      (hN : ∀ (x : (Quo[F]).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (N.pullback x).rank t = m)
      (x : (Mix[F, a]).X.toSchPseudofunctor.CoGrothendieck) (t : x.base) :
      ((stackFiniteLocallyFree_pullback toQ[F, a] N).pullback x).rank t = m :=
    hN ((Pseudofunctor.CoGrothendieck.map toQ[F, a]).obj x) t
  have hW := ((chernOperations_whitney (Mix[F, a]) hM).2 _ _ _ n' n n''
    (hr E' n' hE') (hr E n hE) (hr E'' n'' hE'') f g w h).1 j
  refine apply_transfer_eq_sum hW
    (equivariantOpCap_stablePairTransfer F hF a E n j hE hM (hr E n hE)
      (v + a.pair.dimension - r) (by omega) x) fun p hp => ?_
  have hp' : p.1 + p.2 = j := Finset.mem_antidiagonal.mp hp
  have e := chernOperationTotal_lof (Mix[F, a]) hM (stackFiniteLocallyFree_pullback toQ[F, a] E'')
    n'' (hr E'' n'' hE'') p.2 _ x
  have e2 := equivariantOpCap_stablePairTransfer F hF a E'' n'' p.2 hE'' hM (hr E'' n'' hE'')
    (v + a.pair.dimension - r) (by omega) x
  have e1 := equivariantOpCap_stablePairTransfer F hF a E' n' p.1 hE' hM (hr E' n' hE')
    (v + a.pair.dimension - r - p.2) (by omega)
    (chernOperationsDMStacks (Mix[F, a]) hM (stackFiniteLocallyFree_pullback toQ[F, a] E'')
      n'' (hr E'' n'' hE'') p.2 (v + a.pair.dimension - r) x)
  exact (congrArg cap[F, E', p.1] (e2.trans (congrArg (stablePairTransfer F hF a) e))).trans
    (e1.trans (congrArg (fun z => stablePairTransfer F hF a (chernOperationTotal (Mix[F, a]) hM
      (stackFiniteLocallyFree_pullback toQ[F, a] E') n' (hr E' n' hE') p.1 z)) e.symm))

set_option backward.isDefEq.respectTransparency false in
/-- Caps with equivariant Chern classes in degrees above the rank vanish. -/
theorem equivariantOpCap_chernClass_eq_zero_of_rank_lt (F : AffineEquivariantDMStack k r)
    (N : StackFiniteLocallyFreeModule (Quo[F]).X) (n j : ℕ)
    (hN : ∀ (x : (Quo[F]).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (N.pullback x).rank t = n) (hj : n < j) :
    cap[F, N, j] = 0 := by
  refine equivariantChowEnd_ext_of_transfer F j _ _ fun v hF a ha x => ?_
  have hM : IsSeparatedDMFiniteType (Mix[F, a]) := (F.comparisons v).mixedDM a
  have hr (x : (Mix[F, a]).X.toSchPseudofunctor.CoGrothendieck) (t : x.base) :
      ((stackFiniteLocallyFree_pullback toQ[F, a] N).pullback x).rank t = n :=
    hN ((Pseudofunctor.CoGrothendieck.map toQ[F, a]).obj x) t
  have e := chernOperationTotal_lof (Mix[F, a]) hM (stackFiniteLocallyFree_pullback toQ[F, a] N)
    n hr j _ x
  have e0 := chernOperationRankBound (Mix[F, a]) hM (stackFiniteLocallyFree_pullback toQ[F, a] N)
    n hr j hj _ x
  refine (equivariantOpCap_stablePairTransfer F hF a N n j hN hM hr
    (v + a.pair.dimension - r) (by omega) x).trans ?_
  rw [e, e0, map_zero, map_zero]
  rfl

end HodgeAtoms.Stack
