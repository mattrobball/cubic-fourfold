module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation.convolution_order
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.action.coefficient.basic
import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.convolution_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.kernel_reduction
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Submodule.LinearMap

public noncomputable section

open scoped BigOperators

namespace HodgeAtoms

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])

/-- The signed pairing of two families of coefficients, moving the parity of the bulk monomial
past the even part of the first family. -/
noncomputable def bulkPairingConvolution
    {A L : Type} [CommRing A] [AddCommGroup L] [Module A L] [Module ℂ L]
    {M : Type} [AddCommMonoid M] [Finset.HasAntidiagonal M]
    (d : {a : ℕ // 0 < a} → ℕ)
    (Q : L →ₗ[A] L →ₗ[A] A) (par flip : L →ₗ[ℂ] L)
    (f g : M → BulkIndex[d] → L) (q : M) (mb : BulkIndex[d]) : A :=
  ∑ e ∈ Finset.antidiagonal q, ∑ p ∈ Finset.antidiagonal mb.1,
    ∑ s ∈ mb.2.powerset,
      oddMonomialSign d (mb.2 \ s) s •
        Q ((par ^ s.card) (f e.1 (p.1, mb.2 \ s)))
          (flip (g e.2 (p.2, s)))

/-- Defining formula of `bulkPairingConvolution`. -/
theorem bulkPairingConvolution_def
    {A L : Type} [CommRing A] [AddCommGroup L] [Module A L] [Module ℂ L]
    {M : Type} [AddCommMonoid M] [Finset.HasAntidiagonal M]
    (d : {a : ℕ // 0 < a} → ℕ)
    (Q : L →ₗ[A] L →ₗ[A] A) (par flip : L →ₗ[ℂ] L)
    (f g : M → BulkIndex[d] → L) (q : M) (mb : BulkIndex[d]) :
    bulkPairingConvolution (A := A) (L := L) d Q par flip f g q mb =
      ∑ e ∈ Finset.antidiagonal q, ∑ p ∈ Finset.antidiagonal mb.1,
        ∑ s ∈ mb.2.powerset,
          oddMonomialSign d (mb.2 \ s) s •
            Q ((par ^ s.card) (f e.1 (p.1, mb.2 \ s)))
              (flip (g e.2 (p.2, s))) := by
  rfl

/-- Reindexing the signed pairing against a convolved family. -/
theorem bulkPairingConvolution_conv
    {A L : Type} [CommRing A] [AddCommGroup L] [Module A L] [Module ℂ L]
    {M : Type} [AddCommMonoid M] [Finset.HasAntidiagonal M]
    (d : {a : ℕ // 0 < a} → ℕ)
    (Q : L →ₗ[A] L →ₗ[A] A) (par flip : L →ₗ[ℂ] L)
    (hpar : ∀ v, par (par v) = v)
    (K : M → BulkIndex[d] → (L →ₗ[ℂ] L))
    (hKpar : ∀ (q : M) (m : BulkIndex[d]) (v : L),
      par (K q m v) = ((-1 : ℤ) ^ m.2.card) • K q m (par v))
    (f g : M → BulkIndex[d] → L) (q : M) (mb : BulkIndex[d]) :
    bulkPairingConvolution d Q par flip (bulkKernelConvolution d K f) g q mb =
      ∑ e ∈ Finset.antidiagonal q, ∑ p ∈ Finset.antidiagonal mb.1,
        ∑ U ∈ mb.2.powerset,
          oddMonomialSign d (mb.2 \ U) U •
            bulkPairingConvolution d Q par flip
              (fun q' m' => K q' m' (f e.1 (p.1, mb.2 \ U))) g e.2 (p.2, U) := by
  classical
  have _ := hpar
  have _ := hKpar
  let Raw : (M × M) → (M × M) → ((EvenIdx[d] →₀ ℕ) × (EvenIdx[d] →₀ ℕ)) →
      ((EvenIdx[d] →₀ ℕ) × (EvenIdx[d] →₀ ℕ)) → Finset OddIdx[d] → Finset OddIdx[d] → A :=
    fun e e' p p' s t' =>
      (oddMonomialSign d (mb.2 \ s) s * oddMonomialSign d ((mb.2 \ s) \ t') t') •
        Q ((par ^ s.card) (K e'.1 (p'.1, t') (f e'.2 (p'.2, (mb.2 \ s) \ t'))))
          (flip (g e.2 (p.2, s)))
  let Term : (M × M) → (M × M) → ((EvenIdx[d] →₀ ℕ) × (EvenIdx[d] →₀ ℕ)) →
      ((EvenIdx[d] →₀ ℕ) × (EvenIdx[d] →₀ ℕ)) → Finset OddIdx[d] → Finset OddIdx[d] → A :=
    fun E E' P P' U s =>
      (oddMonomialSign d (mb.2 \ U) U * oddMonomialSign d (U \ s) s) •
        Q ((par ^ s.card) (K E'.1 (P'.1, U \ s) (f E.1 (P.1, mb.2 \ U))))
          (flip (g E'.2 (P'.2, s)))
  have hL_raw :
      bulkPairingConvolution d Q par flip (bulkKernelConvolution d K f) g q mb =
        ∑ e ∈ Finset.antidiagonal q, ∑ p ∈ Finset.antidiagonal mb.1,
          ∑ s ∈ mb.2.powerset, ∑ e' ∈ Finset.antidiagonal e.1,
            ∑ p' ∈ Finset.antidiagonal p.1, ∑ t' ∈ (mb.2 \ s).powerset,
              Raw e e' p p' s t' := by
    rw [bulkPairingConvolution_def]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun s _ => ?_
    rw [map_bulkKernelConvolution]
    rw [bulkKernelConvolution_def]
    simp only [map_sum, LinearMap.sum_apply, map_zsmul, LinearMap.smul_apply,
      LinearMap.comp_apply, Finset.smul_sum, smul_smul]
    rfl
  have hL_norm :
      (∑ e ∈ Finset.antidiagonal q, ∑ p ∈ Finset.antidiagonal mb.1,
        ∑ s ∈ mb.2.powerset, ∑ e' ∈ Finset.antidiagonal e.1,
          ∑ p' ∈ Finset.antidiagonal p.1, ∑ t' ∈ (mb.2 \ s).powerset,
            Raw e e' p p' s t') =
      ∑ E ∈ Finset.antidiagonal q, ∑ E' ∈ Finset.antidiagonal E.2,
        ∑ P ∈ Finset.antidiagonal mb.1, ∑ P' ∈ Finset.antidiagonal P.2,
          ∑ U ∈ mb.2.powerset, ∑ s ∈ U.powerset,
            Term E E' P P' U s := by
    rw [sum_antidiagonal_powerset_reorder (q := q) (p0 := mb.1) (S := mb.2)
      (gM := Prod.fst) (gE := Prod.fst) (P := fun s => (mb.2 \ s).powerset)
      (F := fun e e' p p' s t' => Raw e e' p p' s t')]
    simp_rw [sum_antidiagonal_nested_fst]
    simp_rw [sum_powerset_sdiff]
    refine Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun E' _ =>
      Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun P' _ =>
        Finset.sum_congr rfl fun U hU => Finset.sum_congr rfl fun s hs => ?_
    have hUS : U ⊆ mb.2 := Finset.mem_powerset.mp hU
    have hsU : s ⊆ U := Finset.mem_powerset.mp hs
    have hss : (mb.2 \ s) \ (U \ s) = mb.2 \ U := by
      ext x
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hS, hns⟩, hnot⟩
        exact ⟨hS, fun hxU => hnot ⟨hxU, hns⟩⟩
      · rintro ⟨hS, hxU⟩
        have hns : x ∉ s := fun hxs => hxU (hsU hxs)
        exact ⟨⟨hS, hns⟩, fun h => hxU h.1⟩
    have hsign := oddMonomialSign_sdiff_cocycle d mb.2 U s hsU hUS
    dsimp only [Raw, Term]
    rw [hss, hsign]
  have hR_raw :
      (∑ e ∈ Finset.antidiagonal q, ∑ p ∈ Finset.antidiagonal mb.1,
        ∑ U ∈ mb.2.powerset,
          oddMonomialSign d (mb.2 \ U) U •
            bulkPairingConvolution d Q par flip
              (fun q' m' => K q' m' (f e.1 (p.1, mb.2 \ U))) g e.2 (p.2, U)) =
      ∑ e ∈ Finset.antidiagonal q, ∑ p ∈ Finset.antidiagonal mb.1,
        ∑ U ∈ mb.2.powerset, ∑ e' ∈ Finset.antidiagonal e.2,
          ∑ p' ∈ Finset.antidiagonal p.2, ∑ s ∈ U.powerset,
            Term e e' p p' U s := by
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun U _ => ?_
    rw [bulkPairingConvolution_def]
    simp only [Finset.smul_sum, smul_smul]
    rfl
  have hR_norm :
      (∑ e ∈ Finset.antidiagonal q, ∑ p ∈ Finset.antidiagonal mb.1,
        ∑ U ∈ mb.2.powerset, ∑ e' ∈ Finset.antidiagonal e.2,
          ∑ p' ∈ Finset.antidiagonal p.2, ∑ s ∈ U.powerset,
            Term e e' p p' U s) =
      ∑ E ∈ Finset.antidiagonal q, ∑ E' ∈ Finset.antidiagonal E.2,
        ∑ P ∈ Finset.antidiagonal mb.1, ∑ P' ∈ Finset.antidiagonal P.2,
          ∑ U ∈ mb.2.powerset, ∑ s ∈ U.powerset,
            Term E E' P P' U s := by
    rw [sum_antidiagonal_powerset_reorder (q := q) (p0 := mb.1) (S := mb.2)
      (gM := Prod.snd) (gE := Prod.snd) (P := fun U => U.powerset)
      (F := fun e e' p p' U s => Term e e' p p' U s)]
  calc
    bulkPairingConvolution d Q par flip (bulkKernelConvolution d K f) g q mb
      = _ := hL_raw
    _ = _ := hL_norm
    _ = _ := hR_norm.symm
    _ = _ := hR_raw.symm

/-- Triangularity of a kernel with respect to a nondegenerate signed pairing: if a family is
paired to zero against every test family of the form `q,m ↦ K q m (test i)`, then it vanishes. -/
theorem bulkPairingConvolution_triangular
    {A L : Type} [CommRing A] [AddCommGroup L] [Module A L] [Module ℂ L]
    {M : Type} [AddCommMonoid M] [Finset.HasAntidiagonal M]
    (d : {a : ℕ // 0 < a} → ℕ)
    (wt : M →+ ℝ) (hwt : ∀ q, 0 ≤ wt q)
    (hwtpos : ∀ q : M, q ≠ 0 → 0 < wt q)
    (hcan : ∀ a b c : M, a + c = b + c → a = b)
    (Q : L →ₗ[A] L →ₗ[A] A) (par flip : L →ₗ[ℂ] L)
    (K : M → BulkIndex[d] → (L →ₗ[ℂ] L))
    (hK : K 0 (0, ∅) = LinearMap.id)
    {ι : Type*} (test : ι → L)
    (hQ : ∀ u : L, (∀ i, Q u (flip (test i)) = 0) → u = 0)
    (N : M → BulkIndex[d] → L)
    (hN : ∀ (i : ι) (q : M) (mb : BulkIndex[d]),
      bulkPairingConvolution d Q par flip N
        (fun q' m' => K q' m' (test i)) q mb = 0) :
    ∀ q mb, N q mb = 0 := by
  classical
  have hmain : ∀ j : M × BulkIndex[d], N j.1 j.2 = 0 := by
    intro j
    induction j using (bulkIndexBelow_wellFounded d wt hwt hwtpos hcan).induction with
    | _ j ih =>
      rcases j with ⟨q, mb⟩
      have hbelow : ∀ (e : M × M)
            (p : (EvenIdx[d] →₀ ℕ) × (EvenIdx[d] →₀ ℕ))
            (s : Finset OddIdx[d]),
          e ∈ Finset.antidiagonal q → p ∈ Finset.antidiagonal mb.1 →
          s ∈ mb.2.powerset →
          (e ≠ (q, 0) ∨ p ≠ (mb.1, 0) ∨ s ≠ ∅) →
          N e.1 (p.1, mb.2 \ s) = 0 := by
        intro e p s he hp hs hne
        have he' : e.1 + e.2 = q := Finset.mem_antidiagonal.mp he
        have hp' : p.1 + p.2 = mb.1 := Finset.mem_antidiagonal.mp hp
        have hle : (p.1, mb.2 \ s) ≤ mb :=
          Prod.mk_le_mk.mpr ⟨by rw [← hp']; exact le_add_right le_rfl, Finset.sdiff_subset⟩
        have hne' : (e.1, (p.1, mb.2 \ s)) ≠ (q, mb) := by
          intro hcon
          have h1 : e.1 = q := congrArg Prod.fst hcon
          have hsecond := congrArg Prod.snd hcon
          have h2 : p.1 = mb.1 := congrArg Prod.fst hsecond
          have h3 : mb.2 \ s = mb.2 := congrArg Prod.snd hsecond
          have he2 : e.2 = 0 := hcan e.2 0 e.1 (by
            rw [zero_add]
            calc e.2 + e.1 = e.1 + e.2 := add_comm _ _
              _ = q := he'
              _ = e.1 := h1.symm)
          have he_eq : e = (q, 0) := Prod.ext h1 he2
          have hp2 : p.2 = 0 := by
            apply add_eq_right.mp
            rw [add_comm, hp', h2]
          have hp_eq : p = (mb.1, 0) := Prod.ext h2 hp2
          have hs_eq : s = ∅ := by
            have hdisj : Disjoint mb.2 s := Finset.sdiff_eq_self_iff_disjoint.mp h3
            exact (Finset.disjoint_self_iff_empty s).mp
              (hdisj.mono_left (Finset.mem_powerset.mp hs))
          rcases hne with hne1 | hne2 | hne3
          · exact hne1 he_eq
          · exact hne2 hp_eq
          · exact hne3 hs_eq
        exact ih (e.1, (p.1, mb.2 \ s))
          ⟨⟨e.2, by rw [add_comm, he']⟩, hle, hne'⟩
      apply hQ (N q mb)
      intro i
      have hpc := hN i q mb
      rw [bulkPairingConvolution_def] at hpc
      have h_e : (∑ e ∈ Finset.antidiagonal q,
            ∑ p ∈ Finset.antidiagonal mb.1, ∑ s ∈ mb.2.powerset,
              oddMonomialSign d (mb.2 \ s) s •
                Q ((par ^ s.card) (N e.1 (p.1, mb.2 \ s)))
                  (flip (K e.2 (p.2, s) (test i)))) =
          ∑ p ∈ Finset.antidiagonal mb.1, ∑ s ∈ mb.2.powerset,
              oddMonomialSign d (mb.2 \ s) s •
                Q ((par ^ s.card) (N q (p.1, mb.2 \ s)))
                  (flip (K 0 (p.2, s) (test i))) := by
        refine Finset.sum_eq_single (q, 0) ?_ ?_
        · intro e he hne
          refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun s hs => ?_
          rw [hbelow e p s he hp hs (Or.inl hne)]
          simp
        · intro hnot
          exact absurd (Finset.mem_antidiagonal.mpr (add_zero q)) hnot
      have h_p : (∑ p ∈ Finset.antidiagonal mb.1, ∑ s ∈ mb.2.powerset,
              oddMonomialSign d (mb.2 \ s) s •
                Q ((par ^ s.card) (N q (p.1, mb.2 \ s)))
                  (flip (K 0 (p.2, s) (test i)))) =
          ∑ s ∈ mb.2.powerset,
              oddMonomialSign d (mb.2 \ s) s •
                Q ((par ^ s.card) (N q (mb.1, mb.2 \ s)))
                  (flip (K 0 (0, s) (test i))) := by
        refine Finset.sum_eq_single (mb.1, 0) ?_ ?_
        · intro p hp hne
          refine Finset.sum_eq_zero fun s hs => ?_
          rw [hbelow (q, 0) p s (Finset.mem_antidiagonal.mpr (add_zero q)) hp hs
            (Or.inr (Or.inl hne))]
          simp
        · intro hnot
          exact absurd (Finset.mem_antidiagonal.mpr (add_zero mb.1)) hnot
      have h_s : (∑ s ∈ mb.2.powerset,
              oddMonomialSign d (mb.2 \ s) s •
                Q ((par ^ s.card) (N q (mb.1, mb.2 \ s)))
                  (flip (K 0 (0, s) (test i)))) =
          Q (N q mb) (flip (test i)) := by
        refine (Finset.sum_eq_single ∅ ?_ ?_).trans ?_
        · intro s hs hne
          rw [hbelow (q, 0) (mb.1, 0) s (Finset.mem_antidiagonal.mpr (add_zero q))
            (Finset.mem_antidiagonal.mpr (add_zero mb.1)) hs
            (Or.inr (Or.inr hne))]
          simp
        · intro hnot
          exact absurd (Finset.empty_mem_powerset mb.2) hnot
        · have hsign0 : oddMonomialSign d mb.2 ∅ = 1 := by
            exact oddMonomialSign_empty_right d mb.2
          have hK0 : K 0 (0, ∅) (test i) = test i := by
            rw [hK]
            rfl
          simp only [Finset.sdiff_empty, hsign0, one_zsmul, hK0]
          simp
      rw [← h_s, ← h_p, ← h_e, hpc]
  exact fun q mb => hmain (q, mb)

end HodgeAtoms

