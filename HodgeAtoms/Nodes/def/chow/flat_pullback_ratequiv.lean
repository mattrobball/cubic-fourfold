module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.flat_pullback_cycles
import HodgeAtoms.Nodes.«def».chow.flat_pullback_closed_base_change
import HodgeAtoms.Nodes.«def».chow.flat_pullback_div
import HodgeAtoms.Nodes.«def».chow.ratequiv_finsum
import HodgeAtoms.Nodes.«def».chow.ratequiv_family_cycle
public import TauCeti.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.AlgebraicGeometry.Chow.FlatPullback

/-!
# Flat pullback preserves rational equivalence (Stacks 02S1)

A rational equivalence `α = Σ_j (i_j)_* div(r_j)` on `Y` (a locally finite family of integral
closed subschemes `W_j` of dimension `n + 1`) is pulled back term by term. With
`W'_j = X ×_Y W_j`, the closed-immersion case of Stacks 02RG
(`def.chow.flat_pullback_closed_base_change`) rewrites `f^*((i_j)_* div(r_j))` as the pushforward
of `g_j^* div(r_j)` along `W'_j ⟶ X`, where `g_j : W'_j ⟶ W_j` is again flat of pure relative
dimension `r`; that cycle is rationally equivalent to zero on `W'_j` by the principal-divisor case
(`def.chow.flat_pullback_div`). The `W'_j` lie over the `W_j`, so they form a locally finite
family, and Stacks 02RZ (`def.chow.ratequiv_finsum`) sums the pushforwards.

Proof adapted from AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit
c496df0d9beea9deaeabcea8492605f9a0a2313b,
StacksFrontier/AlgebraicGeometry/Chow/FlatPullback/GeneralRationalEquivalence.lean, Apache-2.0.
Modified: restated on TauCeti's Chow carrier.
-/

@[expose] public section

open AlgebraicGeometry Order CategoryTheory Limits TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Chow Topology

universe u

namespace HodgeAtoms.Chow

variable (k : Type u) [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]
  [Y.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  [LocallyOfFiniteType (Y ↘ Spec (.of k))]

/-- **Stacks 02S1.** Let `f : X ⟶ Y` be flat of pure relative dimension `r` over a field `k`,
between schemes locally of finite type over `k`. Flat pullback sends `n`-cycles rationally
equivalent to zero on `Y` to `(n + r)`-cycles rationally equivalent to zero on `X`. -/
@[blueprint "def.chow.flat_pullback_ratequiv", stacks 02S1]
theorem cyclesFlatPullback_mem_ratEquiv (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [Flat f]
    (r : ℕ) [TauCeti.AlgebraicGeometry.PureRelativeDimension r f] {n : ℤ}
    {α : cyclesOfDimension Y n}
    (hα : haveI : IsLocallyNoetherian Y :=
      LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
      α ∈ RatEquiv Y n) :
    haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
    cyclesPullback k f r α ∈ RatEquiv X (n + r) := by
  classical
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  have : LocallyOfFiniteType (f ≫ Y ↘ Spec (.of k)) := by rw [comp_over]; infer_instance
  have : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f (Y ↘ Spec (.of k))
  obtain ⟨F, hF⟩ := mem_ratEquiv_iff.mp hα
  -- Each `div (r j)` as an `n`-cycle on `W j`.
  have hδ : ∀ j, ∃ δ : cyclesOfDimension (F.W j) n,
      (δ : AlgebraicCycle (F.W j) ℤ) = AlgebraicCycle.div (F.r j) := by
    intro j
    let : (F.W j).Over (Spec (.of k)) := ⟨F.i j ≫ Y ↘ Spec (.of k)⟩
    have : LocallyOfFiniteType (F.W j ↘ Spec (.of k)) :=
      inferInstanceAs (LocallyOfFiniteType (F.i j ≫ Y ↘ Spec (.of k)))
    let G : RatEquivFamily (F.W j) n :=
      { ι := PUnit
        W _ := F.W j
        i _ := 𝟙 _
        genericPoint_mem _ := F.genericPoint_mem j
        r _ := F.r j
        locallyFinite := locallyFinite_of_finite _ }
    refine ⟨⟨G.cycle, RatEquivFamily.cycle_mem_cyclesOfDimension k G⟩, ?_⟩
    ext w
    have := G.component_apply PUnit.unit w
    simp only [G] at this
    simp only [RatEquivFamily.cycle_apply, finsum_unique]
    rw [AlgebraicCycle.div_apply]
    exact this
  choose δ hδ using hδ
  -- The pushforward of `δ j` is the `j`-th summand of the family.
  have hcomp : ∀ j y, (cyclesPushforward (F.i j) (δ j) : AlgebraicCycle Y ℤ) y =
      F.component j y := by
    intro j y
    rw [coe_cyclesPushforward, hδ j, RatEquivFamily.component_def]
  -- The pullback of one term, as a pushforward from `X ×_Y W j`.
  have key : ∀ j, ∃ (T : Scheme.{u}) (_ : IsLocallyNoetherian T) (t : T ⟶ X)
      (_ : IsClosedImmersion t) (β : cyclesOfDimension T (n + r)),
      β ∈ RatEquiv T (n + r) ∧ Set.range t ⊆ f ⁻¹' Set.range (F.i j) ∧
      cyclesPushforward t β = cyclesPullback k f r (cyclesPushforward (F.i j) (δ j)) := by
    intro j
    let : (F.W j).Over (Spec (.of k)) := ⟨F.i j ≫ Y ↘ Spec (.of k)⟩
    have : LocallyOfFiniteType (F.W j ↘ Spec (.of k)) :=
      inferInstanceAs (LocallyOfFiniteType (F.i j ≫ Y ↘ Spec (.of k)))
    let : (pullback f (F.i j)).Over (Spec (.of k)) :=
      ⟨pullback.fst f (F.i j) ≫ X ↘ Spec (.of k)⟩
    have : LocallyOfFiniteType (pullback f (F.i j) ↘ Spec (.of k)) :=
      inferInstanceAs (LocallyOfFiniteType (pullback.fst f (F.i j) ≫ X ↘ Spec (.of k)))
    have : (pullback.snd f (F.i j)).IsOver (Spec (.of k)) := ⟨by
      change pullback.snd f (F.i j) ≫ F.i j ≫ Y ↘ Spec (.of k) =
        pullback.fst f (F.i j) ≫ X ↘ Spec (.of k)
      rw [← pullback.condition_assoc, comp_over]⟩
    have : IsLocallyNoetherian (pullback f (F.i j)) :=
      LocallyOfFiniteType.isLocallyNoetherian (pullback f (F.i j) ↘ Spec (.of k))
    refine ⟨pullback f (F.i j), inferInstance, pullback.fst f (F.i j), inferInstance,
      cyclesPullback k (pullback.snd f (F.i j)) r (δ j), ?_, ?_, ?_⟩
    · exact cyclesFlatPullback_div_mem_ratEquiv k (pullback.snd f (F.i j)) r
        (F.genericPoint_mem j) (F.r j) (hδ j)
    · rintro _ ⟨z, rfl⟩
      exact ⟨pullback.snd f (F.i j) z, by
        rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]⟩
    · obtain ⟨_, _, _, hbc⟩ := cyclesFlatPullback_cyclesPushforward k f r (F.i j) _ _
        (IsPullback.of_hasPullback f (F.i j))
      exact (hbc (δ j)).symm
  choose T hTN t ht β hβ hrange hβeq using key
  have hlf : LocallyFinite fun j ↦ Set.range (t j) :=
    (F.locallyFinite.preimage_continuous f.continuous).subset hrange
  -- The coefficient of `f^* α` is the sum of the coefficients of the pulled back terms.
  have hsum : ∀ x : X, (cyclesPullback k f r α : AlgebraicCycle X ℤ) x =
      ∑ᶠ j, (cyclesPushforward (t j) (β j) : AlgebraicCycle X ℤ) x := by
    intro x
    simp_rw [hβeq, cyclesFlatPullback_apply, hcomp, ← hF, RatEquivFamily.cycle_apply,
      finsum_mul]
    refine TauCeti.finsum_comm ?_
    -- Only finitely many pairs `(y, j)` contribute: `y` generizes `f x`, so it lies in every
    -- neighbourhood of `f x`, which meets finitely many `W j` and, for each, finitely many points
    -- of the support of the `j`-th summand.
    obtain ⟨U, hU, hUfin⟩ := F.locallyFinite_support_component (f x)
    choose V hV hVfin using fun j ↦ (F.component j).supportLocallyFiniteWithinDomain (f x) trivial
    refine (hUfin.biUnion fun j _ ↦ ((hVfin j).prod (Set.finite_singleton j))).subset ?_
    rintro ⟨y, j⟩ hyj
    have h1 : F.component j y ≠ 0 ∧
        (closedSubschemeCycle (pullback.fst f (AlgebraicGeometry.cycleComponentι Y y)) (n + r) :
          AlgebraicCycle X ℤ) x ≠ 0 := by
      simpa [Function.uncurry, mul_ne_zero_iff] using hyj
    have hcl : f x ∈ closure {y} := support_closedSubschemeCycle_pullback_subset f y _ h1.2
    have hspec : ∀ o ∈ 𝓝 (f x), y ∈ o := fun o ho ↦ by
      obtain ⟨_, hyo, rfl⟩ := mem_closure_iff_nhds.mp hcl o ho
      exact hyo
    exact Set.mem_biUnion (x := j) ⟨y, ⟨h1.1, hspec U hU⟩⟩
      ⟨⟨hspec (V j) (hV j), h1.1⟩, rfl⟩
  have := locallyFiniteSum_cyclesPushforward_mem_ratEquiv T t hlf β (fun _ ↦ 0)
    (by simpa using hβ) (α := cyclesPullback k f r α) (β := 0) hsum (by simp)
  simpa using this

end HodgeAtoms.Chow
