module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Logic.Equiv.Sum

public section

open scoped DirectSum

namespace HodgeAtoms

/-- In a direct sum of vector spaces graded by the natural numbers, a homogeneous basis with
degrees `δ` has exactly `finrank F (V n)` members of degree `n`. -/
theorem finrank_eq_card_fiber {F : Type*} [Field F] {V : ℕ → Type*}
    [∀ n, AddCommGroup (V n)] [∀ n, Module F (V n)] {I : Type*} [Finite I]
    (χ : Module.Basis I F (⨁ n, V n)) (δ : I → ℕ)
    (hχ : ∀ i, ∃ a, χ i = DirectSum.of V (δ i) a) (n : ℕ) :
    Module.finrank F (V n) = Nat.card {i : I // δ i = n} := by
  classical
  letI : Fintype I := Fintype.ofFinite I
  let w : {i : I // δ i = n} → V n := fun i => χ i.1 n
  have hof : ∀ i : {i : I // δ i = n}, DirectSum.of V n (w i) = χ i.1 := by
    intro i
    apply DirectSum.ext
    intro j
    by_cases hj : j = n
    · subst j
      exact DirectSum.of_eq_same (β := V) n (w i)
    · have h1 : (DirectSum.of V n (w i)) j = 0 :=
        DirectSum.of_eq_of_ne (β := V) n j (w i) hj
      have h2 : (χ i.1) j = 0 := by
        obtain ⟨a, ha⟩ := hχ i.1
        rw [ha]
        exact DirectSum.of_eq_of_ne (β := V) (δ i.1) j a (fun hji => hj (hji.trans i.2))
      exact h1.trans h2.symm
  have hli : LinearIndependent F w := by
    apply LinearIndependent.of_comp (DirectSum.lof F ℕ V n)
    have hcomp : (DirectSum.lof F ℕ V n : V n →ₗ[F] ⨁ n, V n) ∘ w =
        fun i : {i : I // δ i = n} => χ i.1 := by
      funext i
      change DirectSum.lof F ℕ V n (w i) = χ i.1
      rw [DirectSum.lof_eq_of]
      exact hof i
    rw [hcomp]
    simpa [Function.comp_def] using
      χ.linearIndependent.comp Subtype.val Subtype.val_injective
  have hsp : ⊤ ≤ Submodule.span F (Set.range w) := by
    rw [Submodule.top_le_span_range_iff_forall_exists_fun]
    intro x
    refine ⟨fun i : {i : I // δ i = n} =>
      χ.repr (DirectSum.lof F ℕ V n x) i.1, ?_⟩
    have hrepr := χ.sum_repr (DirectSum.lof F ℕ V n x)
    have htotal : ∑ i : I, χ.repr (DirectSum.lof F ℕ V n x) i • (χ i n) = x := by
      have h := congrArg (DirectSum.component F ℕ V n) hrepr
      have h' : ∑ i : I, χ.repr (DirectSum.lof F ℕ V n x) i • (χ i n) =
          DirectSum.component F ℕ V n
            (∑ i : I, χ.repr (DirectSum.lof F ℕ V n x) i • χ i) := by
        rw [map_sum]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [map_smul]
        exact congrArg (fun y => χ.repr (DirectSum.lof F ℕ V n x) i • y)
          (DirectSum.apply_eq_component (R := F) (M := V) (χ i) n)
      rw [h', h]
      simp
    have hzero : ∑ i : {i : I // ¬ δ i = n},
        χ.repr (DirectSum.lof F ℕ V n x) i.1 • (χ i.1 n) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hcomp0 : χ i.1 n = 0 := by
        obtain ⟨a, ha⟩ := hχ i.1
        rw [ha]
        exact DirectSum.of_eq_of_ne (β := V) (δ i.1) n a (fun h => i.2 h.symm)
      rw [hcomp0]
      exact smul_zero _
    have hsplit := Fintype.sum_subtype_add_sum_subtype (fun i : I => δ i = n)
      (fun i : I => χ.repr (DirectSum.lof F ℕ V n x) i • (χ i n))
    rw [hzero, add_zero] at hsplit
    simpa [w] using hsplit.trans htotal
  let b : Module.Basis {i : I // δ i = n} F (V n) := Module.Basis.mk hli hsp
  exact Module.finrank_eq_nat_card_basis b

/-- Two homogeneous bases of a graded vector space can be matched so that degrees agree and a
common member of degree zero is matched with itself. -/
theorem exists_degree_preserving_numbering {F : Type*} [Field F] {V : ℕ → Type*}
    [∀ n, AddCommGroup (V n)] [∀ n, Module F (V n)] {I J : Type*} [Finite I] [Finite J]
    (χ : Module.Basis I F (⨁ n, V n)) (δ : I → ℕ) (hχ : ∀ i, ∃ a, χ i = DirectSum.of V (δ i) a)
    (φ : Module.Basis J F (⨁ n, V n)) (e : J → ℕ) (hφ : ∀ j, ∃ a, φ j = DirectSum.of V (e j) a)
    (i₀ : I) (j₀ : J) (h₀ : χ i₀ = φ j₀) :
    ∃ σ : I ≃ J, σ i₀ = j₀ ∧ ∀ i, e (σ i) = δ i := by
  classical
  haveI : Fintype I := Fintype.ofFinite I
  haveI : Fintype J := Fintype.ofFinite J
  have hfib : ∀ n : ℕ,
      Nat.card {i : I // δ i = n} = Nat.card {j : J // e j = n} := by
    intro n
    exact (finrank_eq_card_fiber χ δ hχ n).symm.trans (finrank_eq_card_fiber φ e hφ n)
  let τn : ∀ n : ℕ, {i : I // δ i = n} ≃ {j : J // e j = n} := fun n => by
    letI : Fintype {i : I // δ i = n} := Fintype.ofFinite _
    letI : Fintype {j : J // e j = n} := Fintype.ofFinite _
    refine Fintype.equivOfCardEq ?_
    rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
    exact hfib n
  let τ : I ≃ J :=
    (Equiv.sigmaFiberEquiv δ).symm.trans
      ((Equiv.sigmaCongrRight τn).trans (Equiv.sigmaFiberEquiv e))
  have hτdeg : ∀ i : I, e (τ i) = δ i := by
    intro i
    change e ((Equiv.sigmaFiberEquiv e)
      ((Equiv.sigmaCongrRight τn) ((Equiv.sigmaFiberEquiv δ).symm i))) = δ i
    rw [Equiv.sigmaFiberEquiv_apply, Equiv.sigmaCongrRight_apply]
    dsimp only
    exact ((τn ((Equiv.sigmaFiberEquiv δ).symm i).fst
      ((Equiv.sigmaFiberEquiv δ).symm i).snd).property).trans
      (Equiv.sigmaFiberEquiv_symm_apply_fst δ i)
  have hdeg : δ i₀ = e j₀ := by
    by_contra hne
    obtain ⟨a, ha⟩ := hχ i₀
    have ha0 : a ≠ 0 := by
      intro hz
      have hzero : χ i₀ = 0 := by
        rw [ha, hz]
        exact map_zero (DirectSum.of V (δ i₀))
      exact χ.ne_zero i₀ hzero
    obtain ⟨b, hb⟩ := hφ j₀
    have hcomp := congrArg (fun y : ⨁ n, V n => y (δ i₀)) h₀
    have hL : (χ i₀) (δ i₀) = a := by
      rw [ha]
      exact DirectSum.of_eq_same (β := V) (δ i₀) a
    have hR : (φ j₀) (δ i₀) = 0 := by
      rw [hb]
      exact DirectSum.of_eq_of_ne (β := V) (e j₀) (δ i₀) b hne
    rw [hL, hR] at hcomp
    exact ha0 hcomp
  have heq : e (τ i₀) = e j₀ := (hτdeg i₀).trans hdeg
  have hswap : ∀ j : J, e (Equiv.swap (τ i₀) j₀ j) = e j := by
    intro j
    by_cases h1 : j = τ i₀
    · rw [h1, Equiv.swap_apply_left]
      exact heq.symm
    · by_cases h2 : j = j₀
      · rw [h2, Equiv.swap_apply_right]
        exact heq
      · exact congrArg e (Equiv.swap_apply_of_ne_of_ne h1 h2)
  refine ⟨τ.trans (Equiv.swap (τ i₀) j₀), ?_, ?_⟩
  · change Equiv.swap (τ i₀) j₀ (τ i₀) = j₀
    exact Equiv.swap_apply_left _ _
  · intro i
    change e (Equiv.swap (τ i₀) j₀ (τ i)) = δ i
    rw [hswap (τ i)]
    exact hτdeg i

end HodgeAtoms
