module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_map
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerDegree.api
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.component_api.api

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

set_option quotPrecheck false

/-- Coefficientwise extension of linear maps is functorial. -/
theorem borelLoopMap_comp {A B C : Type} [TopologicalSpace A] [MulAction ℂˣ A]
    [ContinuousSMul ℂˣ A] [TopologicalSpace B] [MulAction ℂˣ B] [ContinuousSMul ℂˣ B]
    [TopologicalSpace C] [MulAction ℂˣ C] [ContinuousSMul ℂˣ C]
    (L : BorelCohomologyRing B ℂ →ₗ[ℂ] BorelCohomologyRing C ℂ)
    (M : BorelCohomologyRing A ℂ →ₗ[ℂ] BorelCohomologyRing B ℂ)
    (p : BorelLoopCohomologyRing A ℂ) :
    borelLoopMap L (borelLoopMap M p) = borelLoopMap (L.comp M) p := by
  apply Polynomial.ext
  intro n
  simp only [borelLoopMap_coeff, LinearMap.comp_apply]

/-- A coefficientwise linear map that sends homogeneous Borel components of
degree `k` to components of degree `k + s` shifts the integer loop degree
by `s`. -/
theorem borelLoopMap_mem_borelLoopIntegerDegree_add
    {A B : Type} [TopologicalSpace A] [MulAction ℂˣ A] [ContinuousSMul ℂˣ A]
    [TopologicalSpace B] [MulAction ℂˣ B] [ContinuousSMul ℂˣ B]
    (L : BorelCohomologyRing A ℂ →ₗ[ℂ] BorelCohomologyRing B ℂ) (s : ℕ)
    (hL : ∀ (a : BorelCohomologyRing A ℂ) (k : ℕ), (∀ j ≠ k, a j = 0) →
      ∀ j ≠ k + s, (L a) j = 0)
    (w : ℤ) (p : BorelLoopCohomologyRing A ℂ)
    (hp : p ∈ borelLoopIntegerDegree (R := ℂ) A w) :
    borelLoopMap L p ∈ borelLoopIntegerDegree (R := ℂ) B (w + s) := by
  classical
  rw [mem_borelLoopIntegerDegree_iff] at hp ⊢
  intro n j hj
  rw [borelLoopMap_coeff]
  have hmem := hp n
  by_cases hex : ∃ m0 : ℕ, (m0 : ℤ) + 2 * (n : ℤ) = w
  · obtain ⟨m0, hm0⟩ := hex
    have hconc : ∀ j' ≠ m0, (p.coeff n) j' = 0 := by
      intro j' hj'
      apply hmem j'
      rw [← hm0]
      have : (j' : ℤ) ≠ m0 := by exact_mod_cast hj'
      omega
    have hdecomp : p.coeff n =
        ∑ m ∈ (p.coeff n).support, DirectSum.of _ m ((p.coeff n) m) :=
      (DirectSum.sum_support_of _).symm
    rw [hdecomp, map_sum]
    change DirectSum.component ℂ ℕ _ j
      (∑ m ∈ (p.coeff n).support, L (DirectSum.of _ m ((p.coeff n) m))) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro m hm
    change (L (DirectSum.of _ m ((p.coeff n) m))) j = 0
    have hmne : (p.coeff n) m ≠ 0 := (DFinsupp.mem_support_iff.mp hm)
    have hmeq : (m : ℤ) + 2 * (n : ℤ) = w := by
      by_contra hne
      exact hmne (hmem m hne)
    have hjm : j ≠ m + s := by
      intro hjeq
      apply hj
      rw [← hm0] at hmeq
      have hmmeq : m = m0 := by exact_mod_cast (by omega : (m : ℤ) = m0)
      omega
    exact hL _ _ (fun j' hj' => by
      by_cases h2 : j' = m
      · exact absurd h2 hj'
      · simp only [DirectSum.of_apply,
          dif_neg (show ¬(m = j') from fun h => h2 h.symm)]) j hjm
  · have hzero : p.coeff n = 0 := by
      apply DirectSum.ext
      intro m
      rw [DirectSum.zero_apply]
      apply hmem m
      intro hcontra
      exact hex ⟨m, hcontra⟩
    rw [hzero, map_zero]
    rfl

/-- The coefficientwise codimension-one finite Borel Gysin pushforward
shifts integer loop degree by `2`. -/
theorem borelLoopMap_finiteBorelComplexGysin_mem_borelLoopIntegerDegree_add_two
    {D Y : Type} [TopologicalSpace D] [MulAction ℂˣ D] [ContinuousSMul ℂˣ D]
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (d : ℕ) [ChartedSpace (Fin d → ℂ) D] [ChartedSpace (Fin (d + 1) → ℂ) Y]
    (f : C(D, Y)) (hf : ∀ (t : ℂˣ) (x : D), f (t • x) = t • f x)
    (hD : BorelStageComplexManifolds D d) (hY : BorelStageComplexManifolds Y (d + 1))
    (w : ℤ) (p : BorelLoopCohomologyRing D ℂ)
    (hp : p ∈ borelLoopIntegerDegree (R := ℂ) D w) :
    borelLoopMap (finiteBorelComplexGysin (R := ℂ) d (d + 1) (Nat.le_succ d) f hf hD hY) p ∈
      borelLoopIntegerDegree (R := ℂ) Y (w + 2) := by
  apply borelLoopMap_mem_borelLoopIntegerDegree_add _ 2 _ w p hp
  intro a k hk j hj
  have hdecomp : a = DirectSum.lof ℂ ℕ _ k (a k) := by
    rw [DirectSum.lof_eq_of]
    apply DirectSum.ext
    intro m
    by_cases hmk : m = k
    · subst hmk
      simp [DirectSum.of_apply]
    · rw [hk m hmk]
      simp [DirectSum.of_apply, show k ≠ m from fun h => hmk h.symm]
  rw [hdecomp]
  exact finiteBorelComplexGysin_component_eq_zero d f hf hD hY k j hj (a k)

end HodgeAtoms
