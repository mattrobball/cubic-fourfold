module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Chow.Basic
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic

/-!
# Over a field, the cycle of a rational-equivalence family is an `n`-cycle

Let `k` be a field and `X` a scheme locally of finite type over `k`. For a locally finite family of
integral closed subschemes `W_c ⊆ X` of dimension `n + 1` with nonzero rational functions `r_c`, the
locally finite sum `Σ_c (i_c)_* div(r_c)` is an `n`-cycle: `div(r_c)` is supported on the points of
codimension one of `W_c`, and by the dimension formula
(`TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim`) these have dimension `n`.
This is the fact, noted in Tau Ceti's `Chow/Basic.lean`, that over a field the condition that a
rationally trivial cycle be a `k`-cycle is automatic
([Stacks, Lemma 42.17.1 and Definition 42.19.1](https://stacks.math.columbia.edu/tag/02RV)).
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Order TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

universe u

namespace HodgeAtoms.Chow

/-- Over a field `k`, for `X` locally of finite type over `k`, the cycle `Σ_c (i_c)_* div(r_c)` of a
rational-equivalence family in dimension `n` (integral closed subschemes of dimension `n + 1` with
nonzero rational functions, locally finite) is an `n`-cycle. -/
@[blueprint "def.chow.ratequiv_family_cycle"]
theorem RatEquivFamily.cycle_mem_cyclesOfDimension (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [IsLocallyNoetherian X]
    {n : ℤ} (F : RatEquivFamily X n) : F.cycle ∈ cyclesOfDimension X n := by
  rw [mem_cyclesOfDimension_iff]
  intro x hx
  rw [Function.mem_support, RatEquivFamily.cycle_apply] at hx
  obtain ⟨c, hc⟩ : ∃ c, F.component c x ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (finsum_eq_zero_of_forall_eq_zero h)
  have hxr : x ∈ Set.range (F.i c) := by
    by_contra h
    exact hc (F.component_apply_eq_zero_of_notMem_range c h)
  obtain ⟨w, rfl⟩ := hxr
  rw [F.component_apply] at hc
  have hw1 : coheight w = 1 := by
    by_contra h
    exact hc (Scheme.ord_eq_zero_of_coheight_neq_one h _)
  -- `F.W c` is locally of finite type over `k` through `X`.
  let _ : (F.W c).Over (Spec (.of k)) := ⟨F.i c ≫ X ↘ Spec (.of k)⟩
  have : LocallyOfFiniteType (F.W c ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (F.i c ≫ X ↘ Spec (.of k)))
  obtain ⟨m, hm, hmn⟩ := mem_pointsOfDimension.mp (F.genericPoint_mem c)
  have hgen : coheight (genericPoint (F.W c)) = 0 := by
    rw [coheight_eq_zero]
    intro y _
    exact (genericPoint_spec (F.W c)).specializes trivial
  have hdw := (coheight_add_height_eq_topologicalKrullDim k w).trans
    (coheight_add_height_eq_topologicalKrullDim k (genericPoint (F.W c))).symm
  have hdw2 : coheight w + height w =
      coheight (genericPoint (F.W c)) + height (genericPoint (F.W c)) := by
    exact_mod_cast hdw
  rw [hgen, hm, hw1, zero_add] at hdw2
  have hfin : height w ≠ ⊤ := by
    intro htop
    rw [htop] at hdw2
    simp at hdw2
  obtain ⟨h, hh⟩ := ENat.ne_top_iff_exists.mp hfin
  rw [← hh] at hdw2
  have hdw' : 1 + h = m := by exact_mod_cast hdw2
  refine mem_pointsOfDimension.mpr ⟨h, ?_, by omega⟩
  rw [Scheme.Hom.height_apply_eq_height, ← hh]

end HodgeAtoms.Chow
