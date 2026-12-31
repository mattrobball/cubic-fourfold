module

public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_ordering_projective.generic_support_function.avoid
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Generic heights

For finitely many finite families of vectors, indexed by one set of labels, there are integers on
the labels such that, added to any large multiple of given heights, they have linearly independent
tight vectors for every linear form.
-/

public section

namespace HodgeAtoms

open Filter Topology

/-- Finitely many finite families `x c` of vectors have common integral perturbations `F` of heights
such that for large `N` the vectors of `x c` at which a linear form takes the values
`N * h j + F (gl c j)` are linearly independent. -/
theorem exists_generic_heights {C G : Type*} [Finite C] {ι : C → Type*} [∀ c, Finite (ι c)]
    {V : C → Type*} [∀ c, AddCommGroup (V c)] [∀ c, Module ℝ (V c)] (x : ∀ c, ι c → V c)
    (gl : ∀ c, ι c → G) (hgl : ∀ c, Function.Injective (gl c)) :
    ∃ F : G → ℤ, ∀ (c : C) (h : ι c → ℝ), ∀ᶠ N : ℕ in atTop, ∀ m : V c →ₗ[ℝ] ℝ,
      LinearIndependent ℝ fun j : {j // m (x c j) = N * h j + F (gl c j)} => x c j := by
  classical
  have := fun c => Fintype.ofFinite (ι c)
  have hrel : ∀ (c : C) (A : {A : Set (ι c) // ¬ LinearIndepOn ℝ (x c) A}), ∃ β : ι c → ℝ,
      (∀ j ∉ A.1, β j = 0) ∧ ∑ j, β j • x c j = 0 ∧ ∃ j, β j ≠ 0 := by
    rintro c ⟨A, hA⟩
    rw [linearIndepOn_iff] at hA
    push Not at hA
    obtain ⟨l, hl, hl0, hne⟩ := hA
    refine ⟨l, (Finsupp.mem_supported' ℝ l).1 hl, ?_, Finsupp.ne_iff.1 hne⟩
    rw [Finsupp.linearCombination_apply] at hl0
    rwa [Finsupp.sum_fintype l (fun j a => a • x c j) fun j => zero_smul ℝ _] at hl0
  choose β hβA hβ0 hβne using hrel
  let S : Set G := Set.range fun p : Σ c, ι c => gl p.1 p.2
  have := Fintype.ofFinite S
  have := Fintype.ofFinite (Σ c : C, {A : Set (ι c) // ¬ LinearIndepOn ℝ (x c) A})
  let s : ∀ c, ι c → S := fun c j => ⟨gl c j, ⟨c, j⟩, rfl⟩
  have hs : ∀ c, Function.Injective (s c) := fun c j j' h => hgl c (congrArg Subtype.val h)
  obtain ⟨F, hF⟩ := exists_int_avoid
    (fun (p : Σ c : C, {A : Set (ι c) // ¬ LinearIndepOn ℝ (x c) A}) (g : S) =>
      ∑ j, if s p.1 j = g then β p.1 p.2 j else 0) (by
      rintro ⟨c, A⟩
      obtain ⟨j, hj⟩ := hβne c A
      refine ⟨s c j, ?_⟩
      rw [Finset.sum_eq_single j (fun j' _ h => ite_eq_right fun h' => absurd (hs c h') h)
        fun h => absurd (Finset.mem_univ j) h, ite_eq_left rfl]
      exact hj)
  have hF' : ∀ c A, ∑ j, (F (s c j) : ℝ) * β c A j ≠ 0 := fun c A => by
    have h := hF ⟨c, A⟩
    simp only [Finset.mul_sum] at h
    rw [Finset.sum_comm] at h
    simpa only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using h
  obtain ⟨F', hFs⟩ : ∃ F' : G → ℤ, ∀ g : S, F' g = F g :=
    ⟨fun g => if hg : g ∈ S then F ⟨g, hg⟩ else 0, fun g => dite_eq_left g.2⟩
  refine ⟨F', fun c h => ?_⟩
  have hev : ∀ᶠ N : ℕ in atTop, ∀ A : {A : Set (ι c) // ¬ LinearIndepOn ℝ (x c) A},
      (N : ℝ) * ∑ j, h j * β c A j + ∑ j, (F (s c j) : ℝ) * β c A j ≠ 0 := by
    refine Filter.eventually_all.2 fun A => ?_
    by_cases ha : ∑ j, h j * β c A j = 0
    · refine Filter.Eventually.of_forall fun N => ?_
      rw [ha, mul_zero, zero_add]
      exact hF' c A
    · refine (tendsto_natCast_atTop_atTop.eventually (eventually_ne_atTop
        (-(∑ j, (F (s c j) : ℝ) * β c A j) / ∑ j, h j * β c A j))).mono fun N hN h0 => hN ?_
      rw [eq_div_iff ha]
      exact eq_neg_of_add_eq_zero_left h0
  refine hev.mono fun N hN m => ?_
  by_contra hcon
  let A : {A : Set (ι c) // ¬ LinearIndepOn ℝ (x c) A} :=
    ⟨{j | m (x c j) = N * h j + F' (gl c j)}, hcon⟩
  refine hN A ?_
  have h1 : ∑ j, β c A j * m (x c j) = 0 := by
    have h2 := congrArg m (hβ0 c A)
    simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using h2
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← h1]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ A.1
  · have hj' : m (x c j) = N * h j + F' (s c j) := hj
    rw [hj', hFs]
    ring
  · rw [hβA c A j hj]
    ring

end HodgeAtoms
