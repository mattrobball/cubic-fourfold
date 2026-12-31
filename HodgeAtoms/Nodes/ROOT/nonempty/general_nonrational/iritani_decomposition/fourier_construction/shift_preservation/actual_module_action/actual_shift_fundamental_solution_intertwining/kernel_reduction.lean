module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_localized_seidel_shift
public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift
public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift.api
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation.convolution_order
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.action.coefficient.basic
import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.action.coefficient.basic.api
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finsupp.Indicator

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj BigOperators TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Index" => {a : ℕ // 0 < a}

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])

/-! ### Pure algebra helpers for signed bulk convolutions -/

/-- The sign of sorting odd monomials satisfies the associativity (cocycle) rule on pairwise
disjoint sets. -/
theorem oddMonomialSign_cocycle (d : {a : ℕ // 0 < a} → ℕ)
    {a b c : Finset {x : {n : ℕ // 0 < n} // Odd (d x)}}
    (hab : Disjoint a b) (hbc : Disjoint b c) :
    oddMonomialSign d a b * oddMonomialSign d (a ∪ b) c =
      oddMonomialSign d b c * oddMonomialSign d a (b ∪ c) := by
  classical
  have hind : ∀ {s t : Finset {x : {n : ℕ // 0 < n} // Odd (d x)}}, Disjoint s t →
      Finsupp.indicator (s ∪ t) (fun _ _ => (1 : ℕ)) =
        Finsupp.indicator s (fun _ _ => 1) + Finsupp.indicator t (fun _ _ => 1) := by
    intro s t hst
    ext x
    rw [Finsupp.add_apply, Finsupp.indicator_apply, Finsupp.indicator_apply,
      Finsupp.indicator_apply]
    by_cases hs : x ∈ s
    · have hnt : x ∉ t := Finset.disjoint_left.mp hst hs
      simp [Finset.mem_union, hs, hnt]
    · by_cases ht : x ∈ t
      · simp [Finset.mem_union, hs, ht]
      · simp [Finset.mem_union, hs, ht]
  rw [oddMonomialSign_def, oddMonomialSign_def, oddMonomialSign_def, oddMonomialSign_def]
  rw [hind hab, hind hbc]
  let par : {x : {n : ℕ // 0 < n} // Odd (d x)} → ZMod 2 := fun _ => 1
  have h1 : TauCeti.koszulExponent par
      (Finsupp.indicator a (fun _ _ => (1 : ℕ)) + Finsupp.indicator b (fun _ _ => 1))
      (Finsupp.indicator c (fun _ _ => (1 : ℕ))) =
    TauCeti.koszulExponent par (Finsupp.indicator a (fun _ _ => 1))
        (Finsupp.indicator c (fun _ _ => 1)) +
      TauCeti.koszulExponent par (Finsupp.indicator b (fun _ _ => 1))
        (Finsupp.indicator c (fun _ _ => 1)) := by
    have h := congrArg (fun f : ({x : {n : ℕ // 0 < n} // Odd (d x)} →₀ ℕ) →+ ℕ =>
        f (Finsupp.indicator c (fun _ _ => (1 : ℕ))))
      (map_add (TauCeti.koszulExponent par)
        (Finsupp.indicator a (fun _ _ => 1)) (Finsupp.indicator b (fun _ _ => 1)))
    simpa using h
  have h2 : TauCeti.koszulExponent par (Finsupp.indicator a (fun _ _ => (1 : ℕ)))
      (Finsupp.indicator b (fun _ _ => 1) + Finsupp.indicator c (fun _ _ => 1)) =
    TauCeti.koszulExponent par (Finsupp.indicator a (fun _ _ => 1))
        (Finsupp.indicator b (fun _ _ => 1)) +
      TauCeti.koszulExponent par (Finsupp.indicator a (fun _ _ => 1))
        (Finsupp.indicator c (fun _ _ => 1)) := by
    simpa using map_add (TauCeti.koszulExponent par (Finsupp.indicator a (fun _ _ => 1)))
      (Finsupp.indicator b (fun _ _ => 1)) (Finsupp.indicator c (fun _ _ => 1))
  rw [h1, h2, pow_add, pow_add]
  ring

/-- For a nested antidiagonal sum whose inner index splits the first component of the outer one,
reassociate the sum so that the outer index carries the sum of the two kernels and the inner one
carries the two kernel indices. -/
theorem sum_antidiagonal_nested_fst {M N : Type*}
    [AddCommMonoid M] [Finset.HasAntidiagonal M] [AddCommMonoid N]
    (q : M) (H : (M × M) → (M × M) → N) :
    (∑ e ∈ Finset.antidiagonal q, ∑ e' ∈ Finset.antidiagonal e.1, H e e')
      = ∑ E ∈ Finset.antidiagonal q, ∑ E' ∈ Finset.antidiagonal E.2,
          H (E'.1 + E.1, E'.2) (E'.1, E.1) := by
  classical
  rw [Finset.sum_sigma' (Finset.antidiagonal q) (fun e : M × M => Finset.antidiagonal e.1)
        (fun e e' => H e e')]
  rw [Finset.sum_sigma' (Finset.antidiagonal q) (fun E : M × M => Finset.antidiagonal E.2)
        (fun E E' => H (E'.1 + E.1, E'.2) (E'.1, E.1))]
  refine Finset.sum_nbij'
    (fun p : Sigma (fun _ : M × M => M × M) =>
      (⟨(p.2.2, p.2.1 + p.1.2), (p.2.1, p.1.2)⟩ : Sigma (fun _ : M × M => M × M)))
    (fun p : Sigma (fun _ : M × M => M × M) =>
      (⟨(p.2.1 + p.1.1, p.2.2), (p.2.1, p.1.1)⟩ : Sigma (fun _ : M × M => M × M)))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hp ⊢
    rcases hp with ⟨hp1, hp2⟩
    constructor
    · calc p.2.2 + (p.2.1 + p.1.2)
          = (p.2.1 + p.2.2) + p.1.2 := by
              rw [← add_assoc, add_comm p.2.2 p.2.1]
        _ = p.1.1 + p.1.2 := by rw [hp2]
        _ = q := hp1
    · trivial
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hp ⊢
    rcases hp with ⟨hp1, hp2⟩
    constructor
    · calc (p.2.1 + p.1.1) + p.2.2
          = (p.1.1 + p.2.1) + p.2.2 := by rw [add_comm p.2.1 p.1.1]
        _ = p.1.1 + (p.2.1 + p.2.2) := by rw [add_assoc]
        _ = p.1.1 + p.1.2 := by rw [hp2]
        _ = q := hp1
    · trivial
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hp
    rcases hp with ⟨hp1, hp2⟩
    apply Sigma.ext
    · exact Prod.ext hp2 rfl
    · exact heq_of_eq rfl
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hp
    rcases hp with ⟨hp1, hp2⟩
    apply Sigma.ext
    · exact Prod.ext rfl (by rw [hp2])
    · exact heq_of_eq rfl
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hp
    rcases hp with ⟨hp1, hp2⟩
    dsimp only
    rw [hp2]

/-- For a nested antidiagonal sum whose inner index splits the second component of the outer one,
reassociate the sum so that the outer index carries the sum of the two kernels and the inner one
carries the two kernel indices. -/
theorem sum_antidiagonal_nested_snd {M N : Type*}
    [AddCommMonoid M] [Finset.HasAntidiagonal M] [AddCommMonoid N]
    (q : M) (H : (M × M) → (M × M) → N) :
    (∑ e ∈ Finset.antidiagonal q, ∑ e' ∈ Finset.antidiagonal e.2, H e e')
      = ∑ E ∈ Finset.antidiagonal q, ∑ E' ∈ Finset.antidiagonal E.1,
          H (E'.1, E'.2 + E.2) (E'.2, E.2) := by
  classical
  rw [Finset.sum_sigma' (Finset.antidiagonal q) (fun e : M × M => Finset.antidiagonal e.2)
        (fun e e' => H e e')]
  rw [Finset.sum_sigma' (Finset.antidiagonal q) (fun E : M × M => Finset.antidiagonal E.1)
        (fun E E' => H (E'.1, E'.2 + E.2) (E'.2, E.2))]
  refine Finset.sum_nbij'
    (fun p : Sigma (fun _ : M × M => M × M) =>
      (⟨(p.1.1 + p.2.1, p.2.2), (p.1.1, p.2.1)⟩ : Sigma (fun _ : M × M => M × M)))
    (fun p : Sigma (fun _ : M × M => M × M) =>
      (⟨(p.2.1, p.2.2 + p.1.2), (p.2.2, p.1.2)⟩ : Sigma (fun _ : M × M => M × M)))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hp ⊢
    rcases hp with ⟨hp1, hp2⟩
    constructor
    · calc (p.1.1 + p.2.1) + p.2.2
          = p.1.1 + (p.2.1 + p.2.2) := by rw [add_assoc]
        _ = p.1.1 + p.1.2 := by rw [hp2]
        _ = q := hp1
    · trivial
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hp ⊢
    rcases hp with ⟨hp1, hp2⟩
    constructor
    · calc p.2.1 + (p.2.2 + p.1.2)
          = (p.2.1 + p.2.2) + p.1.2 := by rw [add_assoc]
        _ = p.1.1 + p.1.2 := by rw [hp2]
        _ = q := hp1
    · trivial
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hp
    rcases hp with ⟨hp1, hp2⟩
    apply Sigma.ext
    · exact Prod.ext rfl (by rw [hp2])
    · exact heq_of_eq rfl
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hp
    rcases hp with ⟨hp1, hp2⟩
    apply Sigma.ext
    · exact Prod.ext (by rw [hp2]) rfl
    · exact heq_of_eq rfl
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hp
    rcases hp with ⟨hp1, hp2⟩
    dsimp only
    rw [hp2]

/-- Splitting an odd-power set into a subset followed by a subset of its complement is the same
as summing over a subset of the whole set and then over one of its subsets. -/
theorem sum_powerset_sdiff {α N : Type*} [DecidableEq α] [AddCommMonoid N]
    (S : Finset α) (G : Finset α → Finset α → N) :
    (∑ t ∈ S.powerset, ∑ t' ∈ (S \ t).powerset, G t t')
      = ∑ U ∈ S.powerset, ∑ t ∈ U.powerset, G t (U \ t) := by
  classical
  rw [Finset.sum_sigma' S.powerset (fun t => (S \ t).powerset) (fun t t' => G t t')]
  rw [Finset.sum_sigma' S.powerset (fun U => U.powerset) (fun U t => G t (U \ t))]
  refine Finset.sum_nbij'
    (fun p : Sigma (fun _ : Finset α => Finset α) =>
      (⟨p.1 ∪ p.2, p.1⟩ : Sigma (fun _ : Finset α => Finset α)))
    (fun p : Sigma (fun _ : Finset α => Finset α) =>
      (⟨p.2, p.1 \ p.2⟩ : Sigma (fun _ : Finset α => Finset α)))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma] at hp ⊢
    rcases hp with ⟨hp1, hp2⟩
    have hp1' : p.1 ⊆ S := Finset.mem_powerset.mp hp1
    have hp2' : p.2 ⊆ S \ p.1 := Finset.mem_powerset.mp hp2
    constructor
    · refine Finset.mem_powerset.mpr fun x hx => ?_
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · exact hp1' hx1
      · exact (Finset.mem_sdiff.mp (hp2' hx2)).1
    · exact Finset.mem_powerset.mpr Finset.subset_union_left
  · intro p hp
    simp only [Finset.mem_sigma] at hp ⊢
    rcases hp with ⟨hp1, hp2⟩
    have hp1' : p.1 ⊆ S := Finset.mem_powerset.mp hp1
    have hp2' : p.2 ⊆ p.1 := Finset.mem_powerset.mp hp2
    constructor
    · exact Finset.mem_powerset.mpr fun x hx => hp1' (hp2' hx)
    · refine Finset.mem_powerset.mpr fun x hx => ?_
      rcases Finset.mem_sdiff.mp hx with ⟨hx1, hx2⟩
      exact Finset.mem_sdiff.mpr ⟨hp1' hx1, hx2⟩
  · intro p hp
    simp only [Finset.mem_sigma] at hp
    rcases p with ⟨t, t'⟩
    simp only at hp
    rcases hp with ⟨hp1, hp2⟩
    have hp2' : t' ⊆ S \ t := Finset.mem_powerset.mp hp2
    have hdisj : Disjoint t t' := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp (hp2' hx2)).2 hx1
    apply Sigma.ext
    · rfl
    · exact heq_of_eq (Finset.union_sdiff_cancel_left hdisj)
  · intro p hp
    simp only [Finset.mem_sigma] at hp
    rcases p with ⟨U, t⟩
    simp only at hp
    rcases hp with ⟨hp1, hp2⟩
    have hp2' : t ⊆ U := Finset.mem_powerset.mp hp2
    apply Sigma.ext
    · exact Finset.union_sdiff_of_subset hp2'
    · exact heq_of_eq rfl
  · intro p hp
    simp only [Finset.mem_sigma] at hp
    rcases p with ⟨t, t'⟩
    simp only at hp
    rcases hp with ⟨hp1, hp2⟩
    have hp2' : t' ⊆ S \ t := Finset.mem_powerset.mp hp2
    have hdisj : Disjoint t t' := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp (hp2' hx2)).2 hx1
    dsimp only
    rw [Finset.union_sdiff_cancel_left hdisj]

/-- Reorder a five-fold sum whose inner indices depend on the outer indices into the order
outer curve, inner curve, outer even bulk, inner even bulk, outer odd, inner odd. -/
theorem sum_antidiagonal_powerset_reorder
    {M E O N : Type*} [AddCommMonoid M] [Finset.HasAntidiagonal M]
    [AddCommMonoid E] [Finset.HasAntidiagonal E] [AddCommMonoid N]
    (q : M) (p0 : E) (S : Finset O)
    (gM : M × M → M) (gE : E × E → E) (P : Finset O → Finset (Finset O))
    (F : (M × M) → (M × M) → (E × E) → (E × E) → Finset O → Finset O → N) :
    (∑ e ∈ Finset.antidiagonal q, ∑ p ∈ Finset.antidiagonal p0,
      ∑ t ∈ S.powerset, ∑ e' ∈ Finset.antidiagonal (gM e),
      ∑ p' ∈ Finset.antidiagonal (gE p), ∑ t' ∈ P t,
        F e e' p p' t t')
    = ∑ e ∈ Finset.antidiagonal q, ∑ e' ∈ Finset.antidiagonal (gM e),
      ∑ p ∈ Finset.antidiagonal p0, ∑ p' ∈ Finset.antidiagonal (gE p),
      ∑ t ∈ S.powerset, ∑ t' ∈ P t,
        F e e' p p' t t' := by
  calc
    (∑ e ∈ Finset.antidiagonal q, ∑ p ∈ Finset.antidiagonal p0,
      ∑ t ∈ S.powerset, ∑ e' ∈ Finset.antidiagonal (gM e),
      ∑ p' ∈ Finset.antidiagonal (gE p), ∑ t' ∈ P t,
        F e e' p p' t t')
      = ∑ e ∈ Finset.antidiagonal q, ∑ p ∈ Finset.antidiagonal p0,
          ∑ e' ∈ Finset.antidiagonal (gM e), ∑ t ∈ S.powerset,
          ∑ p' ∈ Finset.antidiagonal (gE p), ∑ t' ∈ P t,
            F e e' p p' t t' := by
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun p _ => ?_
        exact Finset.sum_comm
    _ = ∑ e ∈ Finset.antidiagonal q, ∑ e' ∈ Finset.antidiagonal (gM e),
          ∑ p ∈ Finset.antidiagonal p0, ∑ t ∈ S.powerset,
          ∑ p' ∈ Finset.antidiagonal (gE p), ∑ t' ∈ P t,
            F e e' p p' t t' := by
        refine Finset.sum_congr rfl fun e _ => ?_
        exact Finset.sum_comm
    _ = ∑ e ∈ Finset.antidiagonal q, ∑ e' ∈ Finset.antidiagonal (gM e),
          ∑ p ∈ Finset.antidiagonal p0, ∑ p' ∈ Finset.antidiagonal (gE p),
          ∑ t ∈ S.powerset, ∑ t' ∈ P t,
            F e e' p p' t t' := by
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ =>
          Finset.sum_congr rfl fun p _ => ?_
        exact Finset.sum_comm

/-- Applying a linear map to a signed convolution applies it to every kernel coefficient. -/
theorem map_bulkKernelConvolution {H : Type} [AddCommGroup H] [Module ℂ H]
    {M : Type} [AddCommMonoid M] [Finset.HasAntidiagonal M]
    (d : {a : ℕ // 0 < a} → ℕ)
    (L : H →ₗ[ℂ] H) (K : M → BulkIndex[d] → (H →ₗ[ℂ] H))
    (f : M → BulkIndex[d] → H) (q : M) (mb : BulkIndex[d]) :
    L (bulkKernelConvolution d K f q mb) =
      bulkKernelConvolution d (fun q' m' => L.comp (K q' m')) f q mb := by
  simp only [bulkKernelConvolution_def, map_sum, map_zsmul, LinearMap.comp_apply]

/-- The sign identity after splitting `S` into `U` and `U \ t`, with `t ⊆ U ⊆ S`. -/
theorem oddMonomialSign_sdiff_cocycle (d : {a : ℕ // 0 < a} → ℕ)
    (S U t : Finset {x : {n : ℕ // 0 < n} // Odd (d x)})
    (htU : t ⊆ U) (hUS : U ⊆ S) :
    oddMonomialSign d (S \ t) t * oddMonomialSign d (S \ U) (U \ t)
      = oddMonomialSign d (S \ U) U * oddMonomialSign d (U \ t) t := by
  classical
  have hab : Disjoint (S \ U) (U \ t) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1
  have hbc : Disjoint (U \ t) t := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (Finset.mem_sdiff.mp hx).2 hy
  have h1 : (S \ U) ∪ (U \ t) = S \ t := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (⟨hS, hU⟩ | ⟨hU, ht⟩)
      · exact ⟨hS, fun hxt => hU (htU hxt)⟩
      · exact ⟨hUS hU, ht⟩
    · rintro ⟨hS, ht⟩
      by_cases hxU : x ∈ U
      · exact Or.inr ⟨hxU, ht⟩
      · exact Or.inl ⟨hS, hxU⟩
  have h2 : (U \ t) ∪ t = U := by
    rw [Finset.union_comm, Finset.union_sdiff_of_subset htU]
  calc
    oddMonomialSign d (S \ t) t * oddMonomialSign d (S \ U) (U \ t)
      = oddMonomialSign d (S \ U) (U \ t) * oddMonomialSign d (S \ t) t := by rw [mul_comm]
    _ = oddMonomialSign d (S \ U) (U \ t) *
          oddMonomialSign d ((S \ U) ∪ (U \ t)) t := by rw [h1]
    _ = oddMonomialSign d (U \ t) t *
          oddMonomialSign d (S \ U) ((U \ t) ∪ t) := by
        rw [oddMonomialSign_cocycle d hab hbc]
    _ = oddMonomialSign d (S \ U) U * oddMonomialSign d (U \ t) t := by
        rw [h2, mul_comm]

/-- Signed convolution of kernels is associative. -/
theorem bulkKernelConvolution_assoc {H : Type} [AddCommGroup H] [Module ℂ H]
    {M : Type} [AddCommMonoid M] [Finset.HasAntidiagonal M]
    (d : {a : ℕ // 0 < a} → ℕ)
    (K K' : M → BulkIndex[d] → (H →ₗ[ℂ] H))
    (f : M → BulkIndex[d] → H) (q : M) (mb : BulkIndex[d]) :
    bulkKernelConvolution d K (bulkKernelConvolution d K' f) q mb =
      bulkKernelConvolution d (fun q m =>
        ∑ e ∈ Finset.antidiagonal q, ∑ p ∈ Finset.antidiagonal m.1,
          ∑ t ∈ m.2.powerset,
            oddMonomialSign d (m.2 \ t) t •
              (K e.1 (p.1, t)).comp (K' e.2 (p.2, m.2 \ t))) f q mb := by
  classical
  let stars : M → BulkIndex[d] → (H →ₗ[ℂ] H) := fun q m =>
    ∑ e ∈ Finset.antidiagonal q, ∑ p ∈ Finset.antidiagonal m.1,
      ∑ t ∈ m.2.powerset,
        oddMonomialSign d (m.2 \ t) t •
          (K e.1 (p.1, t)).comp (K' e.2 (p.2, m.2 \ t))
  let Raw : (M × M) → (M × M) → ((EvenIdx[d] →₀ ℕ) × (EvenIdx[d] →₀ ℕ)) →
      ((EvenIdx[d] →₀ ℕ) × (EvenIdx[d] →₀ ℕ)) → Finset OddIdx[d] → Finset OddIdx[d] → H :=
    fun e e' p p' t t' =>
      (oddMonomialSign d (mb.2 \ t) t * oddMonomialSign d ((mb.2 \ t) \ t') t') •
        (K e.1 (p.1, t) (K' e'.1 (p'.1, t') (f e'.2 (p'.2, (mb.2 \ t) \ t'))))
  let Term : (M × M) → (M × M) → ((EvenIdx[d] →₀ ℕ) × (EvenIdx[d] →₀ ℕ)) →
      ((EvenIdx[d] →₀ ℕ) × (EvenIdx[d] →₀ ℕ)) → Finset OddIdx[d] → Finset OddIdx[d] → H :=
    fun E e P p U t =>
      (oddMonomialSign d (mb.2 \ U) U * oddMonomialSign d (U \ t) t) •
        (K e.1 (p.1, t) (K' e.2 (p.2, U \ t) (f E.2 (P.2, mb.2 \ U))))
  have hL_raw : bulkKernelConvolution d K (bulkKernelConvolution d K' f) q mb =
      ∑ e ∈ Finset.antidiagonal q, ∑ p ∈ Finset.antidiagonal mb.1,
        ∑ t ∈ mb.2.powerset, ∑ e' ∈ Finset.antidiagonal e.2,
          ∑ p' ∈ Finset.antidiagonal p.2, ∑ t' ∈ (mb.2 \ t).powerset,
            Raw e e' p p' t t' := by
    rw [bulkKernelConvolution_def]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun t _ => ?_
    rw [map_bulkKernelConvolution]
    rw [bulkKernelConvolution_def]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun e' _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p' _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun t' _ => ?_
    rw [smul_smul, LinearMap.comp_apply]
  have hL_norm :
      (∑ e ∈ Finset.antidiagonal q, ∑ p ∈ Finset.antidiagonal mb.1,
        ∑ t ∈ mb.2.powerset, ∑ e' ∈ Finset.antidiagonal e.2,
          ∑ p' ∈ Finset.antidiagonal p.2, ∑ t' ∈ (mb.2 \ t).powerset,
            Raw e e' p p' t t') =
      ∑ E ∈ Finset.antidiagonal q, ∑ E' ∈ Finset.antidiagonal E.1,
        ∑ P ∈ Finset.antidiagonal mb.1, ∑ P' ∈ Finset.antidiagonal P.1,
          ∑ U ∈ mb.2.powerset, ∑ t ∈ U.powerset,
            Term E E' P P' U t := by
    rw [sum_antidiagonal_powerset_reorder (q := q) (p0 := mb.1) (S := mb.2)
      (gM := Prod.snd) (gE := Prod.snd) (P := fun t => (mb.2 \ t).powerset)
      (F := fun e e' p p' t t' => Raw e e' p p' t t')]
    simp_rw [sum_antidiagonal_nested_snd]
    simp_rw [sum_powerset_sdiff]
    refine Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun E' _ =>
      Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun P' _ =>
        Finset.sum_congr rfl fun U hU => Finset.sum_congr rfl fun t ht => ?_
    have hUS : U ⊆ mb.2 := Finset.mem_powerset.mp hU
    have htU : t ⊆ U := Finset.mem_powerset.mp ht
    have hss : (mb.2 \ t) \ (U \ t) = mb.2 \ U := by
      ext x
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hS, hnt⟩, hnot⟩
        exact ⟨hS, fun hxU => hnot ⟨hxU, hnt⟩⟩
      · rintro ⟨hS, hxU⟩
        have hnt : x ∉ t := fun hxt => hxU (htU hxt)
        exact ⟨⟨hS, hnt⟩, fun h => hxU h.1⟩
    have hsign := oddMonomialSign_sdiff_cocycle d mb.2 U t htU hUS
    dsimp only [Raw, Term]
    rw [hss, hsign]
  have hR : bulkKernelConvolution d stars f q mb =
      ∑ E ∈ Finset.antidiagonal q, ∑ P ∈ Finset.antidiagonal mb.1,
        ∑ U ∈ mb.2.powerset, ∑ e ∈ Finset.antidiagonal E.1,
          ∑ p ∈ Finset.antidiagonal P.1, ∑ t ∈ U.powerset,
            Term E e P p U t := by
    rw [bulkKernelConvolution_def]
    refine Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun P _ =>
      Finset.sum_congr rfl fun U _ => ?_
    dsimp only [stars]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      Finset.smul_sum, smul_smul]
    rfl
  have hR_norm :
      (∑ E ∈ Finset.antidiagonal q, ∑ P ∈ Finset.antidiagonal mb.1,
        ∑ U ∈ mb.2.powerset, ∑ e ∈ Finset.antidiagonal E.1,
          ∑ p ∈ Finset.antidiagonal P.1, ∑ t ∈ U.powerset,
            Term E e P p U t) =
      ∑ E ∈ Finset.antidiagonal q, ∑ e ∈ Finset.antidiagonal E.1,
        ∑ P ∈ Finset.antidiagonal mb.1, ∑ p ∈ Finset.antidiagonal P.1,
          ∑ U ∈ mb.2.powerset, ∑ t ∈ U.powerset,
            Term E e P p U t := by
    rw [sum_antidiagonal_powerset_reorder (q := q) (p0 := mb.1) (S := mb.2)
      (gM := Prod.fst) (gE := Prod.fst) (P := fun U => U.powerset)
      (F := fun E e P p U t => Term E e P p U t)]
  calc
    bulkKernelConvolution d K (bulkKernelConvolution d K' f) q mb
      = _ := hL_raw
    _ = _ := hL_norm
    _ = bulkKernelConvolution d stars f q mb := by
        rw [← hR_norm]
        exact hR.symm

/-! ### The rational shift as a kernel composition on families -/

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "F[" X ", " I "]" => ComplexPoint (W[X, I]).over
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

variable (ω : AmpleRealDivisorClass (W[X, I]).scheme) (degree : Index → ℕ)

local notation "Energy[" X ", " I ", " ω "]" =>
  (ampleCurveEnergy (W[X, I]).structureMap ω).comp (D[X, I]).subtype
local notation "L[" X ", " I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ
local notation "Grading[" X ", " I "]" =>
  (⟨localizedBorelLoopDegree F[X, I] ℂ, localizedBorelLoopDegree_isInternal F[X, I] ℂ⟩ :
    TauCeti.InternalGrading ℂ L[X, I] ℤ)
local notation "C[" X ", " I ", " ω ", " degree "]" =>
  gradedNovikovBulkCompletion ℂ L[X, I] Grading[X, I] D[X, I] (novikovCurveDegree W[X, I])
    Energy[X, I, ω] degree
local notation "BulkMonomial[" degree "]" =>
  (({a : Index // Even (degree a)} →₀ ℕ) × Finset {a : Index // Odd (degree a)})
local notation "coeff[" X ", " I ", " ω ", " degree "]" =>
  gradedNovikovBulkCoeff ℂ L[X, I] Grading[X, I] D[X, I] (novikovCurveDegree W[X, I])
    Energy[X, I, ω] degree

/-- Lookup of a coefficient family at the effective class whose ordinary coordinate is a given
ordinary coordinate. -/
noncomputable def masterRationalShiftAt
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (degree : Index → ℕ) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    (v : D[X, I] → BulkMonomial[degree] → L[X, I]) →
    (s : masterOrdinaryCoordinateSubgroup N₁[X.over]) →
    (m : BulkMonomial[degree]) → L[X, I] :=
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  open Classical in
  fun v s m =>
    if h : ∃ q' : D[X, I],
        masterEffectiveOrdinaryCoordinate X I r hr hcodim g q' = s then
      v h.choose m
    else 0

open Classical in
/-- Unfolding equation for `masterRationalShiftAt`. -/
theorem masterRationalShiftAt_apply
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (degree : Index → ℕ) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (v : D[X, I] → BulkMonomial[degree] → L[X, I])
      (s : masterOrdinaryCoordinateSubgroup N₁[X.over])
      (m : BulkMonomial[degree]),
      masterRationalShiftAt X I r hr hcodim g degree v s m =
        if h : ∃ q' : D[X, I],
            masterEffectiveOrdinaryCoordinate X I r hr hcodim g q' = s then
          v h.choose m
        else 0 := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  intro v s m
  rfl

/-- Composition of the rational shift with a coefficient family: the three fixed components
applied to the family translated to the coordinates prescribed by the fixed-restriction
formulas. -/
noncomputable def masterRationalShiftComp
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (degree : Index → ℕ) (k : ℤ) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    (D[X, I] → BulkMonomial[degree] → L[X, I]) →
      D[X, I] → BulkMonomial[degree] → L[X, I] :=
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  let off : masterOrdinaryCoordinateSubgroup N₁[X.over] :=
    ⟨(0, ![min 0 k, 0, 0]), rfl⟩
  let xk : masterOrdinaryCoordinateSubgroup N₁[X.over] :=
    ⟨(0, ![k, 0, 0]), rfl⟩
  let yk : masterOrdinaryCoordinateSubgroup N₁[X.over] :=
    ⟨(0, ![0, k, 0]), rfl⟩
  fun v q m =>
    let cq : masterOrdinaryCoordinateSubgroup N₁[X.over] :=
      masterEffectiveOrdinaryCoordinate X I r hr hcodim g q
    masterBulkShiftComponentX X I r hr hcodim g k
        (masterRationalShiftAt X I r hr hcodim g degree v (cq + off - xk) m) +
      masterBulkShiftComponentZ X I r hr hcodim g k
        (masterRationalShiftAt X I r hr hcodim g degree v (cq + off - yk) m) +
      masterBulkShiftComponentXt X I r hr hcodim g k
        (masterRationalShiftAt X I r hr hcodim g degree v (cq + off) m)

/-- Unfolding equation for `masterRationalShiftComp`. -/
theorem masterRationalShiftComp_apply
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (degree : Index → ℕ) (k : ℤ) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (v : D[X, I] → BulkMonomial[degree] → L[X, I])
      (q : D[X, I]) (m : BulkMonomial[degree]),
      masterRationalShiftComp X I r hr hcodim g degree k v q m =
        let off : masterOrdinaryCoordinateSubgroup N₁[X.over] :=
          ⟨(0, ![min 0 k, 0, 0]), rfl⟩
        let xk : masterOrdinaryCoordinateSubgroup N₁[X.over] :=
          ⟨(0, ![k, 0, 0]), rfl⟩
        let yk : masterOrdinaryCoordinateSubgroup N₁[X.over] :=
          ⟨(0, ![0, k, 0]), rfl⟩
        let cq : masterOrdinaryCoordinateSubgroup N₁[X.over] :=
          masterEffectiveOrdinaryCoordinate X I r hr hcodim g q
        masterBulkShiftComponentX X I r hr hcodim g k
            (masterRationalShiftAt X I r hr hcodim g degree v (cq + off - xk) m) +
          masterBulkShiftComponentZ X I r hr hcodim g k
            (masterRationalShiftAt X I r hr hcodim g degree v (cq + off - yk) m) +
          masterBulkShiftComponentXt X I r hr hcodim g k
            (masterRationalShiftAt X I r hr hcodim g degree v (cq + off) m) := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  intro v q m
  rfl

/-- The coefficient formula of the rational bulk shift in terms of the three fixed-component
maps acting on translated coefficient families. -/
theorem masterRationalBulkShift_coeff_shift
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass (W[X, I]).scheme) (degree : Index → ℕ) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (k : ℤ) (f : C[X, I, ω, degree]) (q : D[X, I]) (m : BulkMonomial[degree]),
      coeff[X, I, ω, degree] q m
          (masterRationalBulkShift X I r hr hcodim g ω degree k f) =
        masterRationalShiftComp X I r hr hcodim g degree k
          (fun q m => coeff[X, I, ω, degree] q m f) q m := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  intro k f q m
  rw [masterRationalBulkShift_coeff (X := X) (I := I) (r := r) (hr := hr)
      (hcodim := hcodim) (g := g) (ω := ω) (degree := degree) k f q m]
  rw [masterBulkShift_coeff_components (X := X) (I := I) (r := r) (hr := hr)
      (hcodim := hcodim) (g := g) (ω := ω) (degree := degree) k f m q]
  rw [masterRationalShiftComp_apply]
  simp only [ambientMasterRationalBulkSlice_coeff, masterRationalShiftAt_apply]

end HodgeAtoms
