module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.LinearAlgebra.Submodule.CompleteFiltration
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Set.Finite.Basic

public section

namespace HodgeAtoms

variable {A : Type*} [Ring A] [Algebra ℂ A]
  (grading : ℤ × ZMod 2 → Submodule ℂ A) [GradedRing grading] (F : ℕ → Ideal A)

/-- In a graded algebra with a filtration by homogeneous ideals that is complete in each integer
degree, a Cauchy sequence of elements of one bidegree has a limit of that bidegree. -/
theorem filteredLimit_exists (hanti : Antitone F)
    (hcomp : ∀ w : ℤ, TauCeti.IsCompleteFiltration (fun n =>
      ((F n).restrictScalars ℂ).comap (⨆ p : ZMod 2, grading (w, p)).subtype))
    (hhom : ∀ m x, x ∈ F m → ∀ i, ((DirectSum.decompose grading x i : grading i) : A) ∈ F m)
    (e : ℤ × ZMod 2) (s : ℕ → A) (hs : ∀ n, s n ∈ grading e)
    (hc : ∀ m, ∃ N, ∀ n ≥ N, s n - s N ∈ F m) :
    ∃ x ∈ grading e, ∀ m, ∃ N, ∀ n ≥ N, x - s n ∈ F m := by
  choose N hN using hc
  let R (m : ℕ) : ℕ := (Finset.range (m + 1)).sup N
  have hR (m : ℕ) : N m ≤ R m := Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self m))
  have hR' (m : ℕ) : N m ≤ R (m + 1) :=
    Finset.le_sup (Finset.mem_range.mpr (by omega))
  have hle : grading e ≤ ⨆ p : ZMod 2, grading (e.1, p) :=
    le_iSup (fun p => grading (e.1, p)) e.2
  obtain ⟨l, hl⟩ := (hcomp e.1).exists_limit (fun m => ⟨s (R m), hle (hs _)⟩) fun m => by
    show s (R (m + 1)) - s (R m) ∈ F m
    have h := (F m).sub_mem (hN m _ (hR' m)) (hN m _ (hR m))
    rwa [sub_sub_sub_cancel_right] at h
  refine ⟨((DirectSum.decompose grading l.1 e : grading e) : A), SetLike.coe_mem _, fun m =>
    ⟨N m, fun n hn => ?_⟩⟩
  have h1 : ((DirectSum.decompose grading l.1 e : grading e) : A) - s (R m) ∈ F m := by
    have h := hhom m (l.1 - s (R m)) (hl m) e
    rw [DirectSum.decompose_sub, DirectSum.sub_apply, AddSubgroupClass.coe_sub,
      DirectSum.decompose_of_mem_same grading (hs (R m))] at h
    exact h
  have h2 := (F m).add_mem h1 ((F m).sub_mem (hN m _ (hR m)) (hN m n hn))
  rwa [sub_sub_sub_cancel_right, sub_add_sub_cancel] at h2

/-- The sum of a family of one bidegree with finitely many terms outside each step of the
filtration. -/
theorem filteredSum_exists (hanti : Antitone F)
    (hcomp : ∀ w : ℤ, TauCeti.IsCompleteFiltration (fun n =>
      ((F n).restrictScalars ℂ).comap (⨆ p : ZMod 2, grading (w, p)).subtype))
    (hhom : ∀ m x, x ∈ F m → ∀ i, ((DirectSum.decompose grading x i : grading i) : A) ∈ F m)
    {P : Type*} (e : ℤ × ZMod 2) (t : P → A) (ht : ∀ p, t p ∈ grading e)
    (hfin : ∀ m, {p | t p ∉ F m}.Finite) :
    ∃ x ∈ grading e, ∀ (m : ℕ) (S : Finset P), (∀ p, t p ∉ F m → p ∈ S) →
      x - ∑ p ∈ S, t p ∈ F m := by
  classical
  have key (m : ℕ) (S S' : Finset P) (hS : ∀ p, t p ∉ F m → p ∈ S)
      (hS' : ∀ p, t p ∉ F m → p ∈ S') : ∑ p ∈ S, t p - ∑ p ∈ S', t p ∈ F m := by
    have h (Q : Finset P) (hQ : ∀ p, t p ∉ F m → p ∈ Q) (hQS : Q ⊆ S ∪ S') :
        ∑ p ∈ S ∪ S', t p - ∑ p ∈ Q, t p ∈ F m := by
      rw [← Finset.sum_sdiff hQS, add_sub_cancel_right]
      refine (F m).sum_mem fun p hp => ?_
      by_contra hc
      exact (Finset.mem_sdiff.mp hp).2 (hQ p hc)
    have h' := (F m).sub_mem (h S' hS' Finset.subset_union_right)
      (h S hS Finset.subset_union_left)
    rwa [sub_sub_sub_cancel_left] at h'
  have hB (m n : ℕ) (hmn : m ≤ n) : ∀ p, t p ∉ F m → p ∈ (hfin n).toFinset := fun p hp =>
    (hfin n).mem_toFinset.mpr fun h => hp (hanti hmn h)
  obtain ⟨x, hx, hlim⟩ := filteredLimit_exists grading F hanti hcomp hhom e
    (fun n => ∑ p ∈ (hfin n).toFinset, t p) (fun n => Submodule.sum_mem _ fun p _ => ht p)
    fun m => ⟨m, fun n hn => key m _ _ (hB m n hn) (hB m m le_rfl)⟩
  refine ⟨x, hx, fun m S hS => ?_⟩
  obtain ⟨N, hN⟩ := hlim m
  have h := (F m).add_mem (hN (max N m) (le_max_left _ _))
    (key m _ S (hB m _ (le_max_right N m)) hS)
  rwa [sub_add_sub_cancel] at h

/-- The exponential of an element of bidegree zero whose powers tend to zero. -/
theorem filteredExp_exists (hanti : Antitone F)
    (hcomp : ∀ w : ℤ, TauCeti.IsCompleteFiltration (fun n =>
      ((F n).restrictScalars ℂ).comap (⨆ p : ZMod 2, grading (w, p)).subtype))
    (hhom : ∀ m x, x ∈ F m → ∀ i, ((DirectSum.decompose grading x i : grading i) : A) ∈ F m)
    (t : A) (ht : t ∈ grading (0, 0)) (hnil : ∀ m, ∃ N, ∀ n ≥ N, t ^ n ∈ F m) :
    ∃ x ∈ grading (0, 0), ∀ m, ∃ N, ∀ n ≥ N,
      x - ∑ r ∈ Finset.range n, ((Nat.factorial r : ℂ)⁻¹) • t ^ r ∈ F m := by
  refine filteredLimit_exists grading F hanti hcomp hhom (0, 0) _ (fun n => ?_) fun m => ?_
  · refine Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ ?_
    have h := SetLike.pow_mem_graded (A := grading) r (show t ∈ grading 0 from ht)
    rwa [smul_zero] at h
  · obtain ⟨N, hN⟩ := hnil m
    refine ⟨N, fun n hn => ?_⟩
    rw [← Finset.sum_Ico_eq_sub _ hn]
    refine (F m).sum_mem fun r hr => ?_
    rw [Algebra.smul_def]
    exact (F m).mul_mem_left _ (hN r (Finset.mem_Ico.mp hr).1)

/-- A complex linear combination of finitely many central elements whose powers tend to zero has
powers tending to zero. -/
theorem powTendsto_sum {ι : Type*} (S : Finset ι) (c : ι → ℂ) (v : ι → A)
    (hcent : ∀ i y, Commute (v i) y) (I : Ideal A)
    (hv : ∀ i, ∃ N, ∀ n ≥ N, v i ^ n ∈ I) :
    ∃ N, ∀ n ≥ N, (∑ i ∈ S, c i • v i) ^ n ∈ I := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1, fun n hn => ?_⟩
    rw [Finset.sum_empty, zero_pow (by omega)]
    exact I.zero_mem
  | insert i S hi ih =>
    obtain ⟨N, hN⟩ := hv i
    obtain ⟨N', hN'⟩ := ih
    refine ⟨N + N', fun n hn => ?_⟩
    rw [Finset.sum_insert hi]
    refine I.add_pow_mem_of_pow_mem_of_le_of_commute (m := N) (n := N') ?_ (hN' N' le_rfl)
      (by omega) ((hcent i _).smul_left (c i))
    rw [smul_pow, Algebra.smul_def]
    exact I.mul_mem_left _ (hN N le_rfl)

end HodgeAtoms
