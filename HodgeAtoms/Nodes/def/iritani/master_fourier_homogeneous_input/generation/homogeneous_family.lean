module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.recognition
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Nat

public section

open scoped DirectSum

namespace HodgeAtoms

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])

/-- Only finitely many bulk monomials are visible at a stage of the filtration. -/
theorem gradedNovikovBulkSurvives_finite (d : {a : ℕ // 0 < a} → ℕ) (n : ℕ) :
    {mb : BulkIndex[d] | gradedNovikovBulkSurvives d n mb}.Finite := by
  classical
  have hEvenIdx : {a : EvenIdx[d] | a.1.1 ≤ n + 1}.Finite :=
    Set.Finite.of_injOn (f := fun a : EvenIdx[d] => a.1.1) (t := Set.Icc 1 (n + 1))
      (fun a ha => ⟨a.1.2, ha⟩) (fun a _ b _ h => Subtype.ext (Subtype.ext h))
      (Set.finite_Icc 1 (n + 1))
  have hOddIdx : {a : OddIdx[d] | a.1.1 ≤ n + 1}.Finite :=
    Set.Finite.of_injOn (f := fun a : OddIdx[d] => a.1.1) (t := Set.Icc 1 (n + 1))
      (fun a ha => ⟨a.1.2, ha⟩) (fun a _ b _ h => Subtype.ext (Subtype.ext h))
      (Set.finite_Icc 1 (n + 1))
  have hEven : {f : EvenIdx[d] →₀ ℕ |
      (∀ a, a.1.1 ≤ n + 1 → f a < n + 1) ∧ (∀ a, n + 1 < a.1.1 → f a = 0)}.Finite := by
    refine Set.Finite.of_injOn
      (f := fun (f : EvenIdx[d] →₀ ℕ) (a : {a : EvenIdx[d] // a ∈ hEvenIdx.toFinset}) =>
        if h : f a.1 < n + 1 then (⟨f a.1, h⟩ : Fin (n + 1)) else 0)
      (t := Set.univ) (fun f _ => trivial) ?_ Set.finite_univ
    intro f hf g hg hfg
    ext a
    by_cases ha : a.1.1 ≤ n + 1
    · have hltf : f a < n + 1 := hf.1 a ha
      have hltg : g a < n + 1 := hg.1 a ha
      have hh := congrFun hfg ⟨a, hEvenIdx.mem_toFinset.mpr ha⟩
      simp only [dif_pos hltf, dif_pos hltg] at hh
      exact Fin.ext_iff.mp hh
    · rw [hf.2 a (by omega), hg.2 a (by omega)]
  have hOdd : {s : Finset OddIdx[d] | ∀ a ∈ s, a.1.1 ≤ n + 1 ∧ 0 < n}.Finite := by
    refine Set.Finite.subset (Finset.finite_toSet hOddIdx.toFinset.powerset) fun s hs => ?_
    rw [Finset.mem_coe, Finset.mem_powerset]
    exact fun a ha => hOddIdx.mem_toFinset.mpr (hs a ha).1
  refine (hEven.prod hOdd).subset fun mb hmb => ?_
  have h := (gradedNovikovBulkSurvives_iff d n mb).mp hmb
  exact ⟨⟨fun a => (h.1 a).1, fun a => (h.1 a).2⟩, h.2⟩

/-- When only finitely many curve exponents lie below each energy bound, every homogeneous family is
the family of coefficients of an element of the completion. -/
theorem gradedNovikovBulkCompletion_exists_of_homogeneous (R : Type) [CommRing R] {H : Type}
    [AddCommGroup H] [Module R H] (GH : TauCeti.InternalGrading R H ℤ) {M : Type}
    [AddCommMonoid M] (degM : M →+ ℤ) (wt : M →+ ℝ) (d : {a : ℕ // 0 < a} → ℕ)
    (hwt : ∀ B : ℝ, {q : M | wt q < B}.Finite) (w : ℤ) (c : M → BulkIndex[d] → H)
    (hhom : ∀ q mb, c q mb ∈
      GH.piece (w - degM q - (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1)) :
    ∃ x : gradedNovikovBulkCompletion R H GH M degM wt d,
      ∀ q mb, gradedNovikovBulkCoeff R H GH M degM wt d q mb x = c q mb :=
  gradedNovikovBulkCompletion_exists_of_coeff R GH degM wt d w c hhom fun n =>
    ((hwt _).prod (gradedNovikovBulkSurvives_finite d n)).subset fun _ ht => ⟨ht.2.1, ht.2.2⟩

end HodgeAtoms
