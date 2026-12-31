module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_closed_pushforward.component_difference
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Support
import TauCeti.AlgebraicGeometry.Chow.DivisorClass
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.chernCapComponent
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.genericPoint_cycleComponent_mem_pointsOfDimension

/-!
# The cap product with `c₁(L)` and pushforward along a closed immersion (cycle level)

Let `i : W ⟶ X` be a closed immersion over a field `k`. For an `(n+1)`-cycle `β` on `W`, the
cycle-level cap products `c₁(L) ∩ i_* β` on `X` and `i_*(c₁(i^* L) ∩ β)` (each formed with its own
chosen sections) differ by the pushforward of an `n`-cycle rationally equivalent to zero on `W`:
for each point the two chosen sections live on the same integral closed subscheme and differ by a
rational function. This is the cycle-level form of
[Stacks, Lemma 42.26.4 (Tag 02SX)](https://stacks.math.columbia.edu/tag/02SX) for a closed
immersion. Proof open.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Classical Order Set TopologicalSpace Topology Function

universe u

namespace HodgeAtoms.Chow

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

variable (k : Type u) [Field k] {X : Scheme.{u}} [IsLocallyNoetherian X] [X.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] (L : X.Modules) [SheafOfModules.isInvertible X L]

/-- **`c₁(L) ∩ -` commutes with closed pushforward, up to rational equivalence on the source.**
For a closed immersion `i : W ⟶ X` of schemes locally of finite type over `k` and an
`(n+1)`-cycle `β` on `W`, there is an `n`-cycle `a` on `W`, rationally equivalent to zero on `W`,
with `c₁(L) ∩ i_* β = i_*(c₁(i^* L) ∩ β + a)` as cycles (with the chosen sections of
`cyclesChernCapCycle` on `X` and on `W`). -/
@[blueprint "def.chow.first_chern_cap_closed_pushforward"]
theorem exists_chernCapCycle_cyclesPushforward_eq {n : ℤ} {W : Scheme.{u}} [IsLocallyNoetherian W]
    [W.Over (Spec (.of k))] [LocallyOfFiniteType (W ↘ Spec (.of k))] (i : W ⟶ X)
    [IsClosedImmersion i] [i.IsOver (Spec (.of k))] (β : cyclesOfDimension W (n + 1)) :
    ∃ a ∈ RatEquiv W n,
      chernCapCycle L (cyclesPushforward i β : AlgebraicCycle X ℤ) =
        (cyclesPushforward i
          (cyclesChernCapCycle k ((Scheme.Modules.pullback i).obj L) β + a) :
          AlgebraicCycle X ℤ) := by
  -- `L'` is `i^* L`. At each point of the support of `β`, the two chosen sections differ by a
  -- principal divisor; sum those divisors, weighted by the coefficients of `β`.
  have _ := ‹LocallyOfFiniteType (X ↘ Spec (.of k))›
  let L' : W.Modules := (Scheme.Modules.pullback i).obj L
  have hloc : ∀ ⦃w : W⦄, (β : AlgebraicCycle W ℤ) w ≠ 0 →
      ∃ f : (cycleComponent W w).functionFieldˣ,
        chernCapComponent L (i w) =
          AlgebraicCycle.map i height height
            (chernCapComponent L' w +
              AlgebraicCycle.map (cycleComponentι W w) height height (AlgebraicCycle.div f)) :=
    fun w _ => exists_chernCapComponent_eq_push_add_div L i w
  choose fW hfW using hloc
  let S : Type u := {w : W // (β : AlgebraicCycle W ℤ) w ≠ 0}
  let F : RatEquivFamily W n := {
    ι := S
    W := fun j => cycleComponent W j.1
    i := fun j => cycleComponentι W j.1
    genericPoint_mem := fun j =>
      genericPoint_cycleComponent_mem_pointsOfDimension
        ((mem_cyclesOfDimension_iff.mp β.property) (mem_support.mpr j.2))
    r := fun j => (fW j.2) ^ ((β : AlgebraicCycle W ℤ) j.1)
    locallyFinite := by
      intro z
      obtain ⟨t, ht, hfin⟩ :=
        (β : AlgebraicCycle W ℤ).supportLocallyFiniteWithinDomain z (Set.mem_univ z)
      obtain ⟨O, hOt, hO, hzO⟩ := mem_nhds_iff.mp ht
      refine ⟨O, hO.mem_nhds hzO, ?_⟩
      have hsub : {j : S | (Set.range (cycleComponentι W j.1) ∩ O).Nonempty} ⊆
          Subtype.val ⁻¹' (t ∩ (β : AlgebraicCycle W ℤ).support) := by
        intro j hj
        obtain ⟨y, hyRange, hyO⟩ := hj
        rw [range_cycleComponentι] at hyRange
        have hspec : j.1 ⤳ y := specializes_iff_mem_closure.mpr hyRange
        exact ⟨hOt (hspec.mem_open hO hyO), mem_support.mpr j.2⟩
      exact (Set.Finite.preimage_embedding
        (Function.Embedding.subtype fun w : W => (β : AlgebraicCycle W ℤ) w ≠ 0) hfin).subset hsub }
  have hcycle : F.cycle ∈ cyclesOfDimension W n :=
    TauCeti.AlgebraicGeometry.Chow.RatEquivFamily.cycle_mem_cyclesOfDimension k F
  refine ⟨⟨F.cycle, hcycle⟩, mem_ratEquiv_iff.mpr ⟨F, rfl⟩, ?_⟩
  ext y
  by_cases hy : y ∈ Set.range i
  · obtain ⟨v, rfl⟩ := hy
    -- Off the reduced closure of a support point the component vanishes, so the sum over `X`
    -- reindexes along the injective closed immersion `i`.
    let φ : X → ℤ := fun x =>
      (cyclesPushforward i β : AlgebraicCycle X ℤ) x * chernCapComponent L x (i v)
    have hφ0 : ∀ x, x ∉ Set.range i → φ x = 0 := fun x hx => by
      simp [φ, cyclesPushforward_apply_of_notMem_range β hx]
    have hreindex : ∑ᶠ x, φ x = ∑ᶠ w, φ (i w) := by
      have hmem := finsum_mem_inter_support_eq' φ (Set.range i) Set.univ
        (fun x hx => by
          refine ⟨fun _ => trivial, fun _ => ?_⟩
          by_contra h
          exact hx (hφ0 x h))
      rw [← finsum_mem_univ φ, ← hmem,
        finsum_mem_range (IsClosedImmersion.isClosedEmbedding i).injective]
    have herr (w : W) (hw : (β : AlgebraicCycle W ℤ) w ≠ 0) :
        AlgebraicCycle.map (cycleComponentι W w) height height
            (AlgebraicCycle.div ((fW hw) ^ ((β : AlgebraicCycle W ℤ) w))) v =
          (β : AlgebraicCycle W ℤ) w *
            AlgebraicCycle.map (cycleComponentι W w) height height
              (AlgebraicCycle.div (fW hw)) v := by
      by_cases hv : v ∈ Set.range (cycleComponentι W w)
      · obtain ⟨p, rfl⟩ := hv
        rw [AlgebraicCycle.map_height_apply_of_isClosedImmersion,
          AlgebraicCycle.map_height_apply_of_isClosedImmersion,
          AlgebraicCycle.div_apply, AlgebraicCycle.div_apply, Units.val_zpow_eq_zpow_val,
          Scheme.ord_zpow]
      · rw [AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _ hv,
          AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _ hv, mul_zero]
    let err : W → ℤ := fun w =>
      if h : (β : AlgebraicCycle W ℤ) w ≠ 0 then
        AlgebraicCycle.map (cycleComponentι W w) height height (AlgebraicCycle.div (fW h)) v
      else 0
    have hsplit : ∀ w,
        (β : AlgebraicCycle W ℤ) w * chernCapComponent L (i w) (i v) =
          (β : AlgebraicCycle W ℤ) w * chernCapComponent L' w v +
            (β : AlgebraicCycle W ℤ) w * err w := by
      intro w
      by_cases hw : (β : AlgebraicCycle W ℤ) w ≠ 0
      · rw [hfW hw, AlgebraicCycle.map_height_apply_of_isClosedImmersion,
          Function.locallyFinsuppWithin.coe_add, Pi.add_apply, mul_add]
        congr 1
        simp [err, hw]
      · have hw0 : (β : AlgebraicCycle W ℤ) w = 0 := by simpa using hw
        simp [hw0]
    have hg1 : (support fun w =>
        (β : AlgebraicCycle W ℤ) w * chernCapComponent L' w v).Finite := by
      refine (Function.locallyFinsupp.finite_support_apply
        (fun w => (β : AlgebraicCycle W ℤ) w • chernCapComponent L' w)
        (locallyFinite_support_smul_chernCapComponent L' (β : AlgebraicCycle W ℤ)) v).subset ?_
      intro w hw
      rw [mem_support] at hw ⊢
      simpa [Function.locallyFinsuppWithin.coe_zsmul, Pi.smul_apply, zsmul_eq_mul] using hw
    have hg2 : (support fun w => (β : AlgebraicCycle W ℤ) w * err w).Finite := by
      refine ((Function.locallyFinsupp.finite_support_apply F.component
        F.locallyFinite_support_component v).image Subtype.val).subset ?_
      intro w hwnz
      rw [mem_support] at hwnz
      have hw0 : (β : AlgebraicCycle W ℤ) w ≠ 0 := by
        intro hz
        apply hwnz
        simp [err, hz]
      refine ⟨⟨w, hw0⟩, ?_, rfl⟩
      rw [mem_support, RatEquivFamily.component_def, herr w hw0]
      simpa [err, hw0] using hwnz
    have hcomp : ∀ j : S, F.component j v =
        (β : AlgebraicCycle W ℤ) j.1 * err j.1 := by
      intro j
      rw [RatEquivFamily.component_def, herr j.1 j.2]
      simp [err, j.2]
    -- Left side is the reindexed cap; right side is the cap on `W` plus the principal error.
    rw [chernCapCycle_apply, hreindex]
    have hpush : (fun w => φ (i w)) = fun w =>
        (β : AlgebraicCycle W ℤ) w * chernCapComponent L (i w) (i v) := by
      funext w
      simp [φ, cyclesPushforward_apply]
    rw [hpush]
    have hadd := finsum_add_distrib (f := fun w =>
        (β : AlgebraicCycle W ℤ) w * chernCapComponent L' w v)
      (g := fun w => (β : AlgebraicCycle W ℤ) w * err w) hg1 hg2
    have hsummand : (fun w => (β : AlgebraicCycle W ℤ) w * chernCapComponent L (i w) (i v)) =
        (fun w => (β : AlgebraicCycle W ℤ) w * chernCapComponent L' w v +
          (β : AlgebraicCycle W ℤ) w * err w) := by
      funext w
      exact hsplit w
    rw [hsummand, hadd]
    -- The pushforward along `i` reads the `W`-cycle at `v`.
    have hR : (cyclesPushforward i (cyclesChernCapCycle k L' β + ⟨F.cycle, hcycle⟩) :
        AlgebraicCycle X ℤ) (i v) =
        chernCapCycle L' β v + F.cycle v := by
      rw [coe_cyclesPushforward, AlgebraicCycle.map_height_apply_of_isClosedImmersion,
        AddSubgroup.coe_add]
      have hcoe : ((cyclesChernCapCycle k L' β : cyclesOfDimension W n) : AlgebraicCycle W ℤ) =
          chernCapCycle L' β := rfl
      rw [hcoe, Function.locallyFinsuppWithin.coe_add, Pi.add_apply]
    rw [hR, chernCapCycle_apply, RatEquivFamily.cycle_apply]
    congr 1
    -- The family is indexed by the support, and it vanishes off that support.
    have hzero : ∀ w, (β : AlgebraicCycle W ℤ) w = 0 →
        (β : AlgebraicCycle W ℤ) w * err w = 0 := fun w hw => by simp [hw]
    rw [← finsum_mem_univ (fun w => (β : AlgebraicCycle W ℤ) w * err w)]
    have hS := finsum_mem_inter_support_eq'
      (fun w => (β : AlgebraicCycle W ℤ) w * err w)
      {w | (β : AlgebraicCycle W ℤ) w ≠ 0} Set.univ
      (fun w hwS => by
        refine ⟨fun _ => trivial, fun _ => ?_⟩
        by_contra h
        exact hwS (hzero w (by simpa using h)))
    rw [← hS, ← finsum_set_coe_eq_finsum_mem]
    exact finsum_congr fun j => (hcomp j).symm
  · have hR : (cyclesPushforward i (cyclesChernCapCycle k L' β + ⟨F.cycle, hcycle⟩) :
        AlgebraicCycle X ℤ) y = 0 := by
      rw [coe_cyclesPushforward]
      exact AlgebraicCycle.map_apply_eq_zero_of_notMem_range i height height _ hy
    rw [hR, chernCapCycle_apply]
    refine finsum_eq_zero_of_forall_eq_zero ?_
    intro x
    by_cases hx : x ∈ Set.range i
    · obtain ⟨w, rfl⟩ := hx
      have hsupp : (chernCapComponent L (i w)).support ⊆ closure {(i w : X)} := by
        refine (AlgebraicCycle.support_map_subset_range _ _ _ _).trans ?_
        rw [range_cycleComponentι]
      have hcl : closure {(i w : X)} ⊆ Set.range i := by
        rw [← (IsClosedImmersion.isClosedEmbedding i).isClosed_range.closure_eq]
        exact closure_mono (Set.singleton_subset_iff.mpr ⟨w, rfl⟩)
      have hy0 : chernCapComponent L (i w) y = 0 := by
        rw [← notMem_support]
        intro hs
        exact hy (hcl (hsupp hs))
      rw [cyclesPushforward_apply, hy0, mul_zero]
    · rw [cyclesPushforward_apply_of_notMem_range β hx, zero_mul]

end HodgeAtoms.Chow
