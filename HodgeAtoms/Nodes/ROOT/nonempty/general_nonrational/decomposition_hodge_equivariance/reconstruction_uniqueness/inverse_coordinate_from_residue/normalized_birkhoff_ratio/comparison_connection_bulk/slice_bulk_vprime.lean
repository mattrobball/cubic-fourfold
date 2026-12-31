module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.slice_restriction
import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient.weight
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star.sign_in.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_sum
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.signs
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.grouping
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.support
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum.right_linear
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Multiset

public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped BigOperators Classical
open TauCeti

namespace HodgeAtoms

set_option quotPrecheck false

/-- Iterated Koszul-signed convolution of a list of scalar bulk-monomial families. -/
def koszulListConv {J : Type} [LinearOrder J] (theta : J → ℤ) :
    List ((J →₀ ℕ) → ℂ) → (J →₀ ℕ) → ℂ
  | [], m => if m = 0 then 1 else 0
  | f :: fs, m =>
    if ∀ j, Odd (theta j) → m j ≤ 1 then
      ∑ u ∈ Finset.antidiagonal m,
        bulkKoszulSign theta (u.1.toMultiset.sort (· ≤ ·) ++ u.2.toMultiset.sort (· ≤ ·)).get •
          (f u.1 * koszulListConv theta fs u.2)
    else 0

/-- Finite-slice restriction intertwines iterated Koszul-signed convolutions of lists of
scalar families over `J` with those over `K`. -/
theorem finiteSliceRestrictionCoefficient_koszulListConv
    {K J : Type} [Fintype K] [LinearOrder K] [LinearOrder J]
    (p : K → ZMod 2) (degK : K → ℤ) (theta : J → ℤ)
    (hp : ∀ i, Odd (degK i) ↔ p i = 1)
    (c : K → J →₀ ℂ) (hc : ∀ i j, c i j ≠ 0 → (Odd (theta j) ↔ p i = 1))
    (fs : List ((J →₀ ℕ) → ℂ)) (n : K →₀ ℕ) :
    finiteSliceRestrictionCoefficient p c (koszulListConv theta fs) n =
      koszulListConv degK (fs.map (finiteSliceRestrictionCoefficient p c)) n := by
  induction fs generalizing n with
  | nil =>
    rw [List.map_nil, finiteSliceRestrictionCoefficient_def]
    dsimp only [koszulListConv]
    by_cases hn : n = 0
    · subst hn
      rw [ite_eq_left rfl]
      have h0mem : (0 : J →₀ ℕ) ∈
          ((Finset.univ.biUnion fun i => (c i).support).finsupp fun _ =>
            Finset.range (Finsupp.degree (0 : K →₀ ℕ) + 1)).filter
            (fun m => Finsupp.degree m = Finsupp.degree (0 : K →₀ ℕ)) := by
        rw [Finset.mem_filter, Finset.mem_finsupp_iff]
        refine ⟨⟨fun j hj => by simp at hj, fun j _ => by simp⟩, rfl⟩
      rw [Finset.sum_eq_single (0 : J →₀ ℕ)]
      · simp
      · intro m _ hm
        rw [ite_eq_right hm, smul_zero]
      · intro hnot; exact absurd h0mem hnot
    · rw [ite_eq_right hn]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [Finset.mem_filter] at hm
      have hm0 : m ≠ 0 := by
        intro h0
        apply hn
        exact (Finsupp.degree_eq_zero_iff n).mp (by rw [← hm.2, h0, map_zero])
      rw [ite_eq_right hm0, smul_zero]
  | cons f fs ih =>
    rw [List.map_cons]
    have hstep := finiteSliceRestrictionCoefficient_koszulConv p degK theta hp c hc
      (LinearMap.mul ℂ ℂ) f (koszulListConv theta fs) n
    dsimp only [koszulListConv, LinearMap.mul_apply'] at hstep ⊢
    rw [hstep]
    by_cases hn : ∀ i, Odd (degK i) → n i ≤ 1
    · rw [ite_eq_left hn, ite_eq_left hn]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [ih v.2]
    · rw [ite_eq_right hn, ite_eq_right hn]

/-- At a non-repeating bulk monomial, the iterated Koszul-signed convolution equals the
`finsum` over all monomial lists of matching length summing to `m`. -/
theorem koszulListConv_eq_sum_lists
    {J : Type} [LinearOrder J] (theta : J → ℤ)
    (fs : List ((J →₀ ℕ) → ℂ)) (m : J →₀ ℕ)
    (hm : ∀ j, Odd (theta j) → m j ≤ 1) :
    koszulListConv theta fs m =
      ∑ᶠ ms : List (J →₀ ℕ),
        if ms.length = fs.length ∧ ms.sum = m then
          ((bulkKoszulSign theta ((ms.flatMap fun u => u.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
            ((ms.zip fs).map fun p => p.2 p.1).prod
        else 0 := by
  have hfin_lists : ∀ (k : ℕ) (u : J →₀ ℕ),
      {ms : List (J →₀ ℕ) | ms.length = k ∧ ms.sum = u}.Finite := by
    intro k
    induction k with
    | zero =>
      intro u
      refine (Set.finite_singleton ([] : List (J →₀ ℕ))).subset ?_
      rintro ms ⟨hlen, -⟩
      exact Set.mem_singleton_iff.mpr (List.eq_nil_of_length_eq_zero hlen)
    | succ k ih =>
      intro u
      have hsub : {ms : List (J →₀ ℕ) | ms.length = k + 1 ∧ ms.sum = u} ⊆
          ⋃ p ∈ (Finset.antidiagonal u : Set ((J →₀ ℕ) × (J →₀ ℕ))),
            (fun t => p.1 :: t) '' {t : List (J →₀ ℕ) | t.length = k ∧ t.sum = p.2} := by
        intro ms hms
        cases ms with
        | nil => exact absurd hms.1.symm (Nat.succ_ne_zero _)
        | cons x t =>
          rcases hms with ⟨hlen, hsum_u⟩
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          rw [List.sum_cons] at hsum_u
          refine Set.mem_iUnion₂.mpr ⟨(x, t.sum), ?_, t, ⟨hlen, rfl⟩, rfl⟩
          exact Finset.mem_coe.mpr (Finset.mem_antidiagonal.mpr hsum_u)
      exact ((Finset.finite_toSet (Finset.antidiagonal u)).biUnion fun p _ =>
        (ih p.2).image (fun t => p.1 :: t)).subset hsub
  induction fs generalizing m with
  | nil =>
    dsimp only [koszulListConv]
    rw [finsum_eq_single _ ([] : List (J →₀ ℕ))]
    · by_cases hm0 : m = 0
      · subst hm0
        rw [ite_eq_left rfl, ite_eq_left ⟨rfl, rfl⟩]
        simp only [List.zip_nil_left, List.map_nil, List.prod_nil, mul_one]
        rw [bulkKoszulSign_empty]; simp
      · rw [ite_eq_right hm0, ite_eq_right (fun h => hm0 h.2.symm)]
    · intro ms hms
      rw [ite_eq_right (fun h => hms (List.eq_nil_of_length_eq_zero h.1))]
  | cons f fs ih =>
    dsimp only [koszulListConv]
    rw [ite_eq_left hm]
    let term (ms : List (J →₀ ℕ)) : ℂ :=
      if ms.length = fs.length + 1 ∧ ms.sum = m then
        ((bulkKoszulSign theta ((ms.flatMap fun u => u.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
          ((ms.zip (f :: fs)).map fun p => p.2 p.1).prod
      else 0
    change _ = ∑ᶠ ms, term ms
    have hfin_pair : (Function.support fun q : (J →₀ ℕ) × List (J →₀ ℕ) =>
        term (q.1 :: q.2)).Finite := by
      have hsub : (Function.support fun q : (J →₀ ℕ) × List (J →₀ ℕ) => term (q.1 :: q.2)) ⊆
          (fun ms : List (J →₀ ℕ) => (ms.head!, ms.tail)) ''
            {ms : List (J →₀ ℕ) | ms.length = fs.length + 1 ∧ ms.sum = m} := by
        rintro ⟨x, t⟩ hq
        rw [Function.mem_support] at hq
        have hc : (x :: t).length = fs.length + 1 ∧ (x :: t).sum = m := by
          by_contra hc
          exact hq (ite_eq_right hc)
        exact ⟨x :: t, hc, rfl⟩
      exact ((hfin_lists (fs.length + 1) m).image _).subset hsub
    have hcons_inj : Function.Injective (fun q : (J →₀ ℕ) × List (J →₀ ℕ) => q.1 :: q.2) :=
      fun _ _ h => Prod.ext (List.cons.inj h).1 (List.cons.inj h).2
    have hRHS : ∑ᶠ ms, term ms = ∑ᶠ q : (J →₀ ℕ) × List (J →₀ ℕ), term (q.1 :: q.2) := by
      refine finsum_eq_finsum_comp_of_support _ hcons_inj term ?_
      intro ms hms
      cases ms with
      | nil => exact absurd (ite_eq_right (by simp)) hms
      | cons x t => exact ⟨(x, t), rfl⟩
    rw [hRHS, finsum_curry _ hfin_pair]
    have hanti : ∑ u ∈ Finset.antidiagonal m,
        bulkKoszulSign theta (u.1.toMultiset.sort (· ≤ ·) ++ u.2.toMultiset.sort (· ≤ ·)).get •
          (f u.1 * koszulListConv theta fs u.2) =
        ∑ᶠ x : J →₀ ℕ,
          if hx : x ≤ m then
            bulkKoszulSign theta (x.toMultiset.sort (· ≤ ·) ++ (m - x).toMultiset.sort (· ≤ ·)).get •
              (f x * koszulListConv theta fs (m - x))
          else 0 := by
      let S : Finset (J →₀ ℕ) := (Finset.antidiagonal m).image Prod.fst
      have hsupp : Function.support (fun x : J →₀ ℕ =>
          if hx : x ≤ m then
            bulkKoszulSign theta (x.toMultiset.sort (· ≤ ·) ++ (m - x).toMultiset.sort (· ≤ ·)).get •
              (f x * koszulListConv theta fs (m - x))
          else 0) ⊆ S := by
        intro x hx
        rw [Function.mem_support] at hx
        have hle : x ≤ m := by
          by_contra h
          exact hx (dite_eq_right h)
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(x, m - x),
          Finset.mem_antidiagonal.mpr (add_tsub_cancel_of_le hle), rfl⟩)
      rw [finsum_eq_sum_of_support_subset _ hsupp]
      refine Finset.sum_nbij' Prod.fst (fun x => (x, m - x)) ?_ ?_ ?_ ?_ ?_
      · intro u hu; exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
      · intro x hx
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
        have hadd := Finset.mem_antidiagonal.mp hu
        have hle : u.1 ≤ m := by rw [← hadd]; exact le_self_add
        exact Finset.mem_antidiagonal.mpr (add_tsub_cancel_of_le hle)
      · intro u hu
        have hadd := Finset.mem_antidiagonal.mp hu
        exact Prod.ext rfl (by rw [← hadd, add_tsub_cancel_left])
      · intro _ _; rfl
      · intro u hu
        have hadd := Finset.mem_antidiagonal.mp hu
        have hle : u.1 ≤ m := by rw [← hadd]; exact le_self_add
        have hsub : m - u.1 = u.2 := by rw [← hadd, add_tsub_cancel_left]
        rw [dite_eq_left hle, hsub]
    rw [hanti]
    refine finsum_congr fun x => ?_
    by_cases hx : x ≤ m
    · rw [dite_eq_left hx]
      have hsub_hm : ∀ j, Odd (theta j) → (m - x) j ≤ 1 := by
        intro j hj
        have hle : (m - x) j ≤ m j := by simp
        exact le_trans hle (hm j hj)
      rw [ih (m - x) hsub_hm, zsmul_eq_mul, ← mul_assoc, ← smul_eq_mul, smul_finsum]
      refine finsum_congr fun t => ?_
      dsimp only [term]
      have hcond : (t.length = fs.length ∧ t.sum = m - x) ↔
          ((x :: t).length = fs.length + 1 ∧ (x :: t).sum = m) := by
        simp only [List.length_cons, Nat.add_right_cancel_iff, List.sum_cons]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2, add_tsub_cancel_of_le hx]⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← h2, add_tsub_cancel_left]⟩
      by_cases ht : t.length = fs.length ∧ t.sum = m - x
      · rw [ite_eq_left ht, ite_eq_left (hcond.mp ht), smul_eq_mul]
        have hflat : ((x :: t).flatMap fun u => u.toMultiset.sort (· ≤ ·)) =
            x.toMultiset.sort (· ≤ ·) ++ t.flatMap fun u => u.toMultiset.sort (· ≤ ·) := rfl
        have hsign : bulkKoszulSign theta (((x :: t).flatMap fun u => u.toMultiset.sort (· ≤ ·)).get) =
            bulkKoszulSign theta (x.toMultiset.sort (· ≤ ·) ++ (m - x).toMultiset.sort (· ≤ ·)).get *
              bulkKoszulSign theta ((t.flatMap fun u => u.toMultiset.sort (· ≤ ·)).get) := by
          rw [hflat, bulkKoszulSign_append_get, bulkKoszulSign_sort_get, one_mul,
            bulkCrossList_sort_of_multiset theta x t.sum _ (bulkConcatSort_multiset t),
            ht.2, bulkKoszulSign_sort_append, mul_comm]
        rw [hsign, Int.cast_mul, List.zip_cons_cons, List.map_cons, List.prod_cons]
        ring
      · rw [ite_eq_right ht, ite_eq_right (mt hcond.mpr ht), smul_zero]
    · rw [dite_eq_right hx]
      symm
      refine finsum_eq_zero_of_forall_eq_zero fun t => ?_
      dsimp only [term]
      refine ite_eq_right fun h => hx ?_
      rw [← h.2, List.sum_cons]
      exact le_self_add

/-- Finite-slice restriction intertwines coordinate-weighted sums of ambient `bulkVPrime`
derivatives with slice `bulkVPrime` derivatives on the restricted point and section. -/
theorem finiteSliceRestrictionCoefficient_bulkVPrime
    (Y : SmoothProjectiveComplexVariety)
    {L K J : Type} [AddCommGroup L] [Fintype K] [LinearOrder K] [LinearOrder J]
    (p : K → ZMod 2) (degK : K → ℤ) (theta : J → ℤ)
    (hp : ∀ i, Odd (degK i) ↔ p i = 1)
    (c : K → J →₀ ℂ) (hc : ∀ i j, c i j ≠ 0 → (Odd (theta j) ↔ p i = 1))
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (hb : ∀ i, ∃ x, b i = DirectSum.of _ (deg i) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hτpar : ∀ l m q, (τ l m) q ≠ 0 → (Odd q ↔ Odd (m.sum fun j e => (e : ℤ) * theta j)))
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (a : K) (l : L) (n : K →₀ ℕ)
    (hfin : ∀ (α : J) (m : J →₀ ℕ),
      {s : effectiveNumericalCurveClasses Y.structureMap × (L × (J →₀ ℕ)) ×
          (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ)) |
        (exponent s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.sum = (l, m) ∧
        v s.2.1.1 s.2.1.2 ≠ 0 ∧
        τ s.2.2.1.1 (s.2.2.1.2 + Finsupp.single α 1) ≠ 0 ∧
        ∀ y ∈ s.2.2.2, τ y.1 y.2 ≠ 0}.Finite) :
    ∑ α ∈ (c a).support, c a α •
      finiteSliceRestrictionCoefficient p c
        (bulkVPrime Y theta exponent character b deg B cor τ v α l) n =
    bulkVPrime Y degK exponent character b deg B cor
      (fun l' n' => finiteSliceRestrictionCoefficient p c (τ l') n')
      (fun l' n' => finiteSliceRestrictionCoefficient p c (v l') n') a l n := by
  let HC := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  let C := effectiveNumericalCurveClasses Y.structureMap
  let τK : L → (K →₀ ℕ) → HC := fun l' n' => finiteSliceRestrictionCoefficient p c (τ l') n'
  let vK : L → (K →₀ ℕ) → Polynomial HC := fun l' n' => finiteSliceRestrictionCoefficient p c (v l') n'
  let Lf (j : J) : SuperMvPowerSeries p (AlgHom.id ℂ ℂ) :=
    ∑ i, (c i j) • SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) i
  let W (m : J →₀ ℕ) : SuperMvPowerSeries p (AlgHom.id ℂ ℂ) :=
    ((m.support.sort (· ≤ ·)).map fun j => Lf j ^ m j).prod
  have hsq_iff : ∀ u : K →₀ ℕ, OddSquarefree p u ↔ ∀ i, Odd (degK i) → u i ≤ 1 := fun u => by
    rw [TauCeti.oddSquarefree_iff]
    exact forall_congr' fun i => ⟨fun h hi => h ((hp i).mp hi), fun h hi => h ((hp i).mpr hi)⟩
  -- `W m` vanishes if `m` repeats an odd `J`-variable.
  have hL_sq_zero : ∀ j : J, Odd (theta j) → Lf j * Lf j = 0 := by
    intro j hj
    have hXX : ∀ i₁ i₂ : K, (c i₁ j • SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) i₁) *
        (c i₂ j • SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) i₂) =
        -((c i₂ j • SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) i₂) *
         (c i₁ j • SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) i₁)) := by
      intro i₁ i₂
      by_cases h1 : c i₁ j = 0
      · simp [h1]
      · by_cases h2 : c i₂ j = 0
        · simp [h2]
        · have hp1 : p i₁ = 1 := (hc i₁ j h1).mp hj
          have hp2 : p i₂ = 1 := (hc i₂ j h2).mp hj
          rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
            mul_comm (c i₂ j) (c i₁ j),
            SuperMvPowerSeries.X_mul_X (par := p) (σ := AlgHom.id ℂ ℂ) i₁ i₂,
            hp1, hp2, mul_one, uzpow_one]
          simp [Units.neg_smul, smul_neg]
    have hneg : Lf j * Lf j = -(Lf j * Lf j) := by
      dsimp only [Lf]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_neg_distrib]
      simp_rw [← Finset.sum_neg_distrib]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      refine Finset.sum_congr rfl fun i₂ _ => hXX i₁ i₂
    refine SuperMvPowerSeries.ext (funext fun u => ?_)
    have hu := congrArg (fun s : SuperMvPowerSeries p (AlgHom.id ℂ ℂ) => s.coeff u) hneg
    rw [SuperMvPowerSeries.coeff_neg] at hu
    exact CharZero.eq_neg_self_iff.mp hu
  have hW_rep_zero : ∀ m : J →₀ ℕ, (∃ j, Odd (theta j) ∧ 1 < m j) → W m = 0 := by
    rintro m ⟨j, hj, hmj⟩
    have hj_mem : j ∈ m.support.sort (· ≤ ·) :=
      (Finset.mem_sort (· ≤ ·)).mpr (Finsupp.mem_support_iff.mpr (by omega))
    have hpow : Lf j ^ m j = 0 := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ m j by omega)
      rw [hk, pow_add, pow_two, hL_sq_zero j hj, zero_mul]
    exact List.prod_eq_zero (List.mem_map.mpr ⟨j, hj_mem, hpow⟩)
  -- Case 1: `n` repeats an odd `K`-variable.
  by_cases hn : ∀ i, Odd (degK i) → n i ≤ 1
  swap
  · have hrep : ∃ i, Odd (degK i) ∧ 1 < n i := by
      push Not at hn; exact hn
    rw [bulkVPrime_of_repeated Y degK exponent character b deg B cor τK vK a l n hrep]
    have hnsq : ¬ OddSquarefree p n := fun h => by
      obtain ⟨i, hi, hlt⟩ := hrep
      have := (hsq_iff n).mp h i hi; omega
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [finiteSliceRestrictionCoefficient_def]
    have hz : (∑ m ∈ ((Finset.univ.biUnion fun i => (c i).support).finsupp fun _ =>
        Finset.range (Finsupp.degree n + 1)).filter (fun m => Finsupp.degree m = Finsupp.degree n),
        (W m).coeff n • bulkVPrime Y theta exponent character b deg B cor τ v α l m) = 0 :=
      Finset.sum_eq_zero fun m _ => by
        rw [(W m).coeff_eq_zero_of_not_oddSquarefree hnsq, zero_smul]
    show c a α • _ = 0
    rw [hz, smul_zero]
  -- Case 2: `n` does not repeat any odd `K`-variable.
  have hnotrepK : ¬ ∃ i, Odd (degK i) ∧ 1 < n i := by
    rintro ⟨i, hi, hlt⟩; have := hn i hi; omega
  rw [bulkVPrime_of_not_repeated Y degK exponent character b deg B cor τK vK a l n hnotrepK]
  -- Split LHS into `bulkDerivV1` and `bulkStarTauV` parts.
  have hres_split : ∀ α : J,
      finiteSliceRestrictionCoefficient p c
        (bulkVPrime Y theta exponent character b deg B cor τ v α l) n =
      finiteSliceRestrictionCoefficient p c (bulkDerivV1 theta α v l) n +
      finiteSliceRestrictionCoefficient p c
        (fun m => if ∀ j, Odd (theta j) → m j ≤ 1 then
          bulkStarTauV Y theta exponent character b deg B cor τ v α l m else 0) n := by
    intro α
    rw [finiteSliceRestrictionCoefficient_def, finiteSliceRestrictionCoefficient_def,
      finiteSliceRestrictionCoefficient_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : ∀ j, Odd (theta j) → m j ≤ 1
    · have hnot : ¬ ∃ j, Odd (theta j) ∧ 1 < m j := by
        rintro ⟨j, hj, hlt⟩; have := hm j hj; omega
      rw [bulkVPrime_of_not_repeated Y theta exponent character b deg B cor τ v α l m hnot,
        ite_eq_left hm, smul_add]
    · have hrep : ∃ j, Odd (theta j) ∧ 1 < m j := by push Not at hm; exact hm
      have hW0 : (W m).coeff n = 0 := by rw [hW_rep_zero m hrep, SuperMvPowerSeries.coeff_zero]
      show (W m).coeff n • _ = (W m).coeff n • _ + (W m).coeff n • _
      rw [hW0, zero_smul, zero_smul, zero_smul, add_zero]
  simp_rw [hres_split, smul_add, Finset.sum_add_distrib]
  congr 1
  · -- Part 1: `bulkDerivV1`
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
    have hcoeff_res : ∀ (k' : ℕ) (f : (J →₀ ℕ) → Polynomial HC) (u : K →₀ ℕ),
        (finiteSliceRestrictionCoefficient p c f u).coeff k' =
          finiteSliceRestrictionCoefficient p c (fun m => (f m).coeff k') u := by
      intro k' f u
      rw [finiteSliceRestrictionCoefficient_def, finiteSliceRestrictionCoefficient_def,
        Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun m _ => AddMonoidAlgebra.coeff_smul_apply _ _ _
    change (∑ α ∈ (c a).support, c a α •
        finiteSliceRestrictionCoefficient p c (bulkDerivV1 theta α v l) n).coeff k =
      (bulkDerivV1 degK a vK l n).coeff k
    rw [Polynomial.finsetSum_coeff]
    simp_rw [AddMonoidAlgebra.coeff_smul_apply, hcoeff_res]
    cases k with
    | zero =>
      rw [bulkDerivV1_coeff_zero]
      refine Finset.sum_eq_zero fun α _ => ?_
      have hz : finiteSliceRestrictionCoefficient p c
          (fun m => (bulkDerivV1 theta α v l m).coeff 0) n = 0 := by
        rw [finiteSliceRestrictionCoefficient_def]
        refine Finset.sum_eq_zero fun m _ => by rw [bulkDerivV1_coeff_zero, smul_zero]
      rw [hz, smul_zero]
    | succ k =>
      rw [bulkDerivV1_coeff_succ]
      change _ = _ • (finiteSliceRestrictionCoefficient p c (v l) (n + Finsupp.single a 1)).coeff k
      rw [hcoeff_res]
      have hld := finiteSliceRestrictionCoefficient_leftDeriv p degK theta hp c hc
        (fun m => (v l m).coeff k) a n
      rw [hld]
      refine Finset.sum_congr rfl fun α _ => ?_
      congr 1
      refine congrArg (fun g => finiteSliceRestrictionCoefficient p c g n) (funext fun m => ?_)
      exact bulkDerivV1_coeff_succ theta α v l m k
  · -- Part 2: `bulkStarTauV`
    -- First, parity preservation for `τK`
    have hτKpar : ∀ l' n' q, (τK l' n') q ≠ 0 →
        (Odd q ↔ Odd (n'.sum fun i e => (e : ℤ) * degK i)) := by
      intro l' n' q hne
      dsimp only [τK] at hne
      rw [finiteSliceRestrictionCoefficient_def, DirectSum.sum_apply] at hne
      obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hWne : (W m).coeff n' ≠ 0 := by
        intro h0; apply hm; show ((W m).coeff n' • τ l' m) q = 0; rw [h0, zero_smul]; rfl
      have hτne : (τ l' m) q ≠ 0 := by
        intro h0; apply hm; show ((W m).coeff n' • τ l' m) q = 0
        rw [DirectSum.smul_apply, h0, smul_zero]
      have hodd := sliceLinearWord_coeff_parity p degK theta hp c hc m n' hWne
      rw [hτpar l' m q hτne, bulkOddExp_parity, bulkOddExp_parity, hodd]
    -- Parity cancellation helper for `bulkStarCoeff` on any index set `J'`.
    have hcancel_odd : ∀ {J' : Type} [LinearOrder J'] (th : J' → ℤ)
        (τ' : L → (J' →₀ ℕ) → HC)
        (hpar' : ∀ l' m' q, (τ' l' m') q ≠ 0 → (Odd q ↔ Odd (m'.sum fun j e => (e : ℤ) * th j)))
        (α' : J') (Λ : List (L × (J' →₀ ℕ))) (P₁ : Fin N →₀ ℕ),
        (P₁.toMultiset.sort (· ≤ ·)).length = Λ.length →
        ((Λ.zip (P₁.toMultiset.sort (· ≤ ·))).map fun r => (b.repr (τ' r.1.1 r.1.2)) r.2).prod ≠ 0 →
        ((Λ.map fun y => ((bulkDerivSign th α' y.2 : ℤ) : ℂ)).prod) *
          (-1 : ℂ) ^ (if Odd (th α') then
            bulkOddExp (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) P₁ else 0) = 1 := by
      intro J' _ th τ' hpar' α' Λ P₁ hlen hprod
      rw [bulkDerivSign_prod_list th α' Λ]
      by_cases hα : Odd (th α')
      · rw [ite_eq_left hα, ite_eq_left hα, ← pow_add]
        have hsum_eq : ((bulkOddExp th Λ.sum.2 : ℕ) : ZMod 2) =
            ((bulkOddExp (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) P₁ : ℕ) : ZMod 2) := by
          have hP1 : ((bulkOddExp (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) P₁ : ℕ) : ZMod 2) =
              ((P₁.toMultiset.sort (· ≤ ·)).map fun t =>
                if decide (deg t % 2 = 1) then (1 : ZMod 2) else 0).sum := by
            have h1 := bulkOddExp_toFinsupp_countP deg (P₁.toMultiset.sort (· ≤ ·))
            have hcoe : Multiset.toFinsupp (↑(P₁.toMultiset.sort (· ≤ ·)) : Multiset (Fin N)) = P₁ := by
              rw [Multiset.sort_eq, Finsupp.toMultiset_toFinsupp]
            rw [hcoe] at h1
            rw [h1]
            have hcp : ∀ (w : List (Fin N)),
                ((w.countP fun t => decide (deg t % 2 = 1) : ℕ) : ZMod 2) =
                  (w.map fun t => if decide (deg t % 2 = 1) then (1 : ZMod 2) else 0).sum := by
              intro w
              induction w with
              | nil => simp
              | cons x xs ih =>
                by_cases hx : deg x % 2 = 1
                · simp [hx, ih, add_comm]
                · simp [hx, ih]
            exact hcp _
          rw [bulkOddExp_sum_cast, hP1]
          have hlen' : Λ.length = (P₁.toMultiset.sort (· ≤ ·)).length := hlen.symm
          have hpair : ∀ (i : ℕ) (hi : i < Λ.length),
              ((bulkOddExp th (Λ[i]'hi).2 : ℕ) : ZMod 2) =
                if decide (deg ((P₁.toMultiset.sort (· ≤ ·))[i]'(hlen' ▸ hi)) % 2 = 1)
                then (1 : ZMod 2) else 0 := by
            intro i hi
            have hzip_mem : (Λ[i]'hi, (P₁.toMultiset.sort (· ≤ ·))[i]'(hlen' ▸ hi)) ∈
                Λ.zip (P₁.toMultiset.sort (· ≤ ·)) := by
              have hli : i < (Λ.zip (P₁.toMultiset.sort (· ≤ ·))).length := by
                rw [List.length_zip, ← hlen', min_self]; exact hi
              have hget : (Λ.zip (P₁.toMultiset.sort (· ≤ ·)))[i]'hli =
                  (Λ[i]'hi, (P₁.toMultiset.sort (· ≤ ·))[i]'(hlen' ▸ hi)) := List.getElem_zip
              rw [← hget]
              exact List.getElem_mem hli
            have hrep_ne : b.repr (τ' (Λ[i]'hi).1 (Λ[i]'hi).2)
                ((P₁.toMultiset.sort (· ≤ ·))[i]'(hlen' ▸ hi)) ≠ 0 := by
              intro h0
              exact hprod (List.prod_eq_zero (List.mem_map.mpr ⟨_, hzip_mem, h0⟩))
            have hcomp := bulkRepr_ne_zero_component_ne_zero Y b deg hb _ _ hrep_ne
            have hiff := (hpar' _ _ _ hcomp).trans (bulkOddExp_parity th _)
            have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
            by_cases hodd : Odd (deg ((P₁.toMultiset.sort (· ≤ ·))[i]'(hlen' ▸ hi)))
            · have hdec : decide (deg ((P₁.toMultiset.sort (· ≤ ·))[i]'(hlen' ▸ hi)) % 2 = 1) = true :=
                decide_eq_true (Nat.odd_iff.mp hodd)
              rw [ite_eq_left hdec]
              exact ZMod.natCast_eq_one_iff_odd.mpr (hiff.mp hodd)
            · have hdec : ¬ decide (deg ((P₁.toMultiset.sort (· ≤ ·))[i]'(hlen' ▸ hi)) % 2 = 1) = true := by
                rw [decide_eq_true_eq, ← Nat.odd_iff]; exact hodd
              rw [ite_eq_right hdec]
              rcases hz2 ((bulkOddExp th (Λ[i]'hi).2 : ℕ) : ZMod 2) with h0 | h1
              · exact h0
              · exact absurd (hiff.mpr (ZMod.natCast_eq_one_iff_odd.mp h1)) hodd
          have hmap_eq : (Λ.map fun y => ((bulkOddExp th y.2 : ℕ) : ZMod 2)) =
              (P₁.toMultiset.sort (· ≤ ·)).map fun t =>
                if decide (deg t % 2 = 1) then (1 : ZMod 2) else 0 := by
            refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
            simp only [List.getElem_map]
            exact hpair i (by simpa using h1)
          rw [hmap_eq]
        have h2 : ((bulkOddExp th Λ.sum.2 +
            bulkOddExp (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) P₁ : ℕ) : ZMod 2) =
            ((0 : ℕ) : ZMod 2) := by
          rw [Nat.cast_add, hsum_eq, Nat.cast_zero]
          have hz : ∀ x : ZMod 2, x + x = 0 := by decide
          exact hz _
        exact (bulkNegOnePow_eq_of_cast_eq h2).trans (pow_zero _)
      · rw [ite_eq_right hα, ite_eq_right hα, pow_zero, mul_one]
    -- Finite lattice-tuple set `Lset` covering both `J` and `K`.
    let supp : Finset J := Finset.univ.biUnion fun i => (c i).support
    let Mset : Finset (J →₀ ℕ) :=
      (supp.finsupp fun _ => Finset.range (Finsupp.degree n + 1)).filter
        (fun m => Finsupp.degree m = Finsupp.degree n)
    let LatTuple := C × L × L × List L
    let projLat : C × (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ)) → LatTuple :=
      fun s => (s.1, s.2.1.1, s.2.2.1.1, s.2.2.2.map Prod.fst)
    let Lset : Finset LatTuple :=
      ((c a).support ×ˢ Mset).biUnion fun am =>
        ((hfin am.1 am.2).image projLat).toFinset
    -- Helper: finite set of `P₁ : Fin N →₀ ℕ` with `(P₁.toMultiset.sort).length = len`.
    let Pset (len : ℕ) : Finset (Fin N →₀ ℕ) :=
      (Finset.univ.finsupp fun _ : Fin N => Finset.range (len + 1)).filter
        (fun P₁ => (P₁.toMultiset.sort (· ≤ ·)).length = len)
    have hPset_mem : ∀ (len : ℕ) (P₁ : Fin N →₀ ℕ),
        P₁ ∈ Pset len ↔ (P₁.toMultiset.sort (· ≤ ·)).length = len := by
      intro len P₁
      rw [Finset.mem_filter, Finset.mem_finsupp_iff]
      refine ⟨fun h => h.2, fun h => ⟨⟨fun _ _ => Finset.mem_univ _, fun t _ => ?_⟩, h⟩⟩
      rw [Finset.mem_range]
      have hle : P₁ t ≤ (P₁.toMultiset.sort (· ≤ ·)).length := by
        have hcnt : P₁ t = (P₁.toMultiset.sort (· ≤ ·)).count t := by
          rw [← Multiset.coe_count, Multiset.sort_eq, Finsupp.count_toMultiset]
        rw [hcnt]; exact List.count_le_length
      omega
    -- Index finset `IdxFin` of `(dd, l_v, l_φ, ls, P₁, i₀, t)`.
    let IdxFin : Finset (LatTuple × (Fin N →₀ ℕ) × Fin N × Fin N) :=
      Lset.biUnion fun q =>
        (Pset q.2.2.2.length).biUnion fun P₁ =>
          (Finset.univ : Finset (Fin N)).biUnion fun i₀ =>
            (Finset.univ : Finset (Fin N)).image fun t => (q, P₁, i₀, t)
    have hIdx_mem : ∀ (q : LatTuple) (P₁ : Fin N →₀ ℕ) (i₀ t : Fin N),
        (q, P₁, i₀, t) ∈ IdxFin ↔ q ∈ Lset ∧ (P₁.toMultiset.sort (· ≤ ·)).length = q.2.2.2.length := by
      intro q P₁ i₀ t
      simp only [IdxFin, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
        Prod.mk.injEq]
      constructor
      · rintro ⟨q', hq', P₁', hP₁', i₀', t', ⟨rfl, rfl, rfl, rfl⟩⟩
        exact ⟨hq', (hPset_mem _ _).mp hP₁'⟩
      · rintro ⟨hq, hlen⟩
        exact ⟨q, hq, P₁, (hPset_mem _ _).mpr hlen, i₀, t, rfl, rfl, rfl, rfl⟩
    -- Structure constants `Qc`
    let Qc (i₀ t : Fin N) (dd : C) (P₁ : Fin N →₀ ℕ) (o : Fin N) : ℂ :=
      b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
        (b i₀) (decide (deg i₀ % 2 = 1)) (b t) dd P₁) o
    -- Helper: membership of any nonzero `J`-term in `Lset`.
    have hW_mem_supp : ∀ (m : J →₀ ℕ) (u : K →₀ ℕ), (W m).coeff u ≠ 0 →
        m.support ⊆ supp ∧ Finsupp.degree m = Finsupp.degree u := by
      intro m u hne
      have hx : ∀ j (v' : K →₀ ℕ), (Lf j).coeff v' ≠ 0 →
          v'.sum (fun _ e => (e : ℤ) * 1) = 1 := by
        intro j v' hv'
        dsimp only [Lf] at hv'
        rw [superCoeff_sum] at hv'
        obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv'
        rw [SuperMvPowerSeries.coeff_smul] at hi
        have hv_eq : v' = Finsupp.single i 1 := by
          by_contra hne'
          exact right_ne_zero_of_smul hi (SuperMvPowerSeries.coeff_X_ne hne')
        rw [hv_eq, Finsupp.sum_single_index (by simp)]; simp
      have hdeg : Finsupp.degree m = Finsupp.degree u := by
        have hw := superLinearForms_prod_weight (fun _ : J => (1 : ℤ)) (fun _ : K => (1 : ℤ))
          Lf hx m (m.support.sort (· ≤ ·)) u hne
        have hL : (u.sum fun _ e => (e : ℤ) * 1) = ((Finsupp.degree u : ℕ) : ℤ) := by
          rw [Finsupp.degree_apply]; simp [Finsupp.sum]
        have hR : ((m.support.sort (· ≤ ·)).map fun j => (m j : ℤ) * 1).sum =
            ((Finsupp.degree m : ℕ) : ℤ) := by
          simp only [mul_one]
          rw [← List.sum_toFinset (fun j => (m j : ℤ)) (Finset.sort_nodup _ _),
            Finset.sort_toFinset, Finsupp.degree_apply]
          simp
        rw [hL, hR] at hw
        exact_mod_cast hw.symm
      have hsupp : m.support ⊆ supp := by
        intro j hj
        by_contra hnot
        have hLj : Lf j = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have hci : c i j = 0 := by
            by_contra hne0
            exact hnot (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
              Finsupp.mem_support_iff.mpr hne0⟩)
          rw [hci, zero_smul]
        have hpow : Lf j ^ m j = 0 := by
          rw [hLj, zero_pow (Finsupp.mem_support_iff.mp hj)]
        have hW0 : W m = 0 := List.prod_eq_zero (List.mem_map.mpr ⟨j,
          (Finset.mem_sort (· ≤ ·)).mpr hj, hpow⟩)
        exact hne (by rw [hW0, SuperMvPowerSeries.coeff_zero])
      exact ⟨hsupp, hdeg⟩
    -- Helper: finiteness of `bulkStarTauV` on `K` for `(a, l, n)` and membership in `Lset`.
    have hK_in_Lset : ∀ (dd : C) (ψ φ : L × (K →₀ ℕ)) (Λ : List (L × (K →₀ ℕ))),
        (exponent dd, 0) + ψ + φ + Λ.sum = (l, n) →
        vK ψ.1 ψ.2 ≠ 0 →
        ((fourierLeftBulkCoefficient degK a φ.2 : ℤ) : ℂ) • τK φ.1 (φ.2 + Finsupp.single a 1) ≠ 0 →
        (∀ y ∈ Λ, τK y.1 y.2 ≠ 0) →
        (dd, ψ.1, φ.1, Λ.map Prod.fst) ∈ Lset := by
      intro dd ψ φ Λ hsum hvK hφK hΛK
      -- Extract `m_v` for `vK ψ.1 ψ.2 ≠ 0`
      have hv_ex : ∃ m_v : J →₀ ℕ, m_v.support ⊆ supp ∧ Finsupp.degree m_v = Finsupp.degree ψ.2 ∧
          v ψ.1 m_v ≠ 0 := by
        dsimp only [vK] at hvK
        rw [finiteSliceRestrictionCoefficient_def] at hvK
        obtain ⟨m_v, -, hm_v⟩ := Finset.exists_ne_zero_of_sum_ne_zero hvK
        have ⟨hs, hd⟩ := hW_mem_supp m_v ψ.2 (left_ne_zero_of_smul hm_v)
        exact ⟨m_v, hs, hd, right_ne_zero_of_smul hm_v⟩
      obtain ⟨m_v, hm_v_supp, hm_v_deg, hm_v_ne⟩ := hv_ex
      -- Extract `α ∈ (c a).support` and `m_φ` using `finiteSliceRestrictionCoefficient_leftDeriv`
      have hφ_ex : ∃ α ∈ (c a).support, ∃ m_φ : J →₀ ℕ,
          m_φ.support ⊆ supp ∧ Finsupp.degree m_φ = Finsupp.degree φ.2 ∧
          τ φ.1 (m_φ + Finsupp.single α 1) ≠ 0 := by
        dsimp only [τK] at hφK
        rw [finiteSliceRestrictionCoefficient_leftDeriv p degK theta hp c hc (τ φ.1) a φ.2] at hφK
        obtain ⟨α, hα, hα_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hφK
        have hres_ne := right_ne_zero_of_smul hα_ne
        rw [finiteSliceRestrictionCoefficient_def] at hres_ne
        obtain ⟨m_φ, -, hm_φ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hres_ne
        have ⟨hs, hd⟩ := hW_mem_supp m_φ φ.2 (left_ne_zero_of_smul hm_φ)
        exact ⟨α, hα, m_φ, hs, hd, right_ne_zero_of_smul (right_ne_zero_of_smul hm_φ)⟩
      obtain ⟨α, hα, m_φ, hm_φ_supp, hm_φ_deg, hm_φ_ne⟩ := hφ_ex
      -- Extract `ms : List (J →₀ ℕ)` matching `Λ`
      have hΛ_ex : ∀ y ∈ Λ, ∃ m_y : J →₀ ℕ,
          m_y.support ⊆ supp ∧ Finsupp.degree m_y = Finsupp.degree y.2 ∧ τ y.1 m_y ≠ 0 := by
        intro y hy
        have hy_ne := hΛK y hy
        dsimp only [τK] at hy_ne
        rw [finiteSliceRestrictionCoefficient_def] at hy_ne
        obtain ⟨m_y, -, hm_y⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy_ne
        have ⟨hs, hd⟩ := hW_mem_supp m_y y.2 (left_ne_zero_of_smul hm_y)
        exact ⟨m_y, hs, hd, right_ne_zero_of_smul hm_y⟩
      have hlist_ex : ∀ (L' : List (L × (K →₀ ℕ))),
          (∀ y ∈ L', ∃ m_y : J →₀ ℕ, m_y.support ⊆ supp ∧ Finsupp.degree m_y = Finsupp.degree y.2 ∧
            τ y.1 m_y ≠ 0) →
          ∃ ΛJ : List (L × (J →₀ ℕ)),
            ΛJ.map Prod.fst = L'.map Prod.fst ∧
            ΛJ.sum.2.support ⊆ supp ∧
            Finsupp.degree ΛJ.sum.2 = Finsupp.degree L'.sum.2 ∧
            ∀ y ∈ ΛJ, τ y.1 y.2 ≠ 0 := by
        intro L'
        induction L' with
        | nil =>
          intro _; exact ⟨[], rfl, by simp, by simp, fun _ h => by cases h⟩
        | cons y ys ih =>
          intro hys
          obtain ⟨m_y, hysupp, hydeg, hyne⟩ := hys y List.mem_cons_self
          obtain ⟨ΛJ, hfst, hsupp', hdeg', hall⟩ :=
            ih fun z hz => hys z (List.mem_cons_of_mem y hz)
          refine ⟨(y.1, m_y) :: ΛJ, by simp [hfst], ?_, ?_, ?_⟩
          · show (m_y + ΛJ.sum.2).support ⊆ supp
            exact Finset.Subset.trans Finsupp.support_add (Finset.union_subset hysupp hsupp')
          · show Finsupp.degree (m_y + ΛJ.sum.2) = Finsupp.degree (y.2 + ys.sum.2)
            rw [map_add, map_add, hydeg, hdeg']
          · intro z hz
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact hyne
            · exact hall z hz'
      obtain ⟨ΛJ, hΛJ_fst, hΛJ_supp, hΛJ_deg, hΛJ_ne⟩ := hlist_ex Λ hΛ_ex
      let m : J →₀ ℕ := m_v + m_φ + ΛJ.sum.2
      have hm_deg : Finsupp.degree m = Finsupp.degree n := by
        have hsum2 : ψ.2 + φ.2 + Λ.sum.2 = n := by
          have := congrArg Prod.snd hsum
          simpa using this
        dsimp only [m]
        rw [map_add, map_add, hm_v_deg, hm_φ_deg, hΛJ_deg, ← map_add, ← map_add, hsum2]
      have hm_supp : m.support ⊆ supp :=
        Finset.Subset.trans Finsupp.support_add
          (Finset.union_subset
            (Finset.Subset.trans Finsupp.support_add (Finset.union_subset hm_v_supp hm_φ_supp))
            hΛJ_supp)
      have hm_mem : m ∈ Mset := by
        rw [Finset.mem_filter, Finset.mem_finsupp_iff]
        refine ⟨⟨hm_supp, fun j _ => ?_⟩, hm_deg⟩
        rw [Finset.mem_range, ← hm_deg]
        exact Nat.lt_succ_of_le (by
          rw [Finsupp.degree_apply]
          by_cases hj : j ∈ m.support
          · exact Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) hj
          · rw [Finsupp.notMem_support_iff.mp hj]; exact Nat.zero_le _)
      have hsum1 : exponent dd + ψ.1 + φ.1 + ΛJ.sum.1 = l := by
        have h1 : exponent dd + ψ.1 + φ.1 + Λ.sum.1 = l := congrArg Prod.fst hsum
        have hfst_sum : ∀ (L1 : List (L × (J →₀ ℕ))) (L2 : List (L × (K →₀ ℕ))),
            L1.map Prod.fst = L2.map Prod.fst → L1.sum.1 = L2.sum.1 := by
          intro L1 L2 hEq
          have hl1 : ∀ (L' : List (L × (J →₀ ℕ))), L'.sum.1 = (L'.map Prod.fst).sum := by
            intro L'; induction L' with | nil => rfl | cons x xs ih => exact congrArg (x.1 + ·) ih
          have hl2 : ∀ (L' : List (L × (K →₀ ℕ))), L'.sum.1 = (L'.map Prod.fst).sum := by
            intro L'; induction L' with | nil => rfl | cons x xs ih => exact congrArg (x.1 + ·) ih
          rw [hl1, hl2, hEq]
        rw [hfst_sum ΛJ Λ hΛJ_fst]; exact h1
      have hmem_fin : (dd, (ψ.1, m_v), (φ.1, m_φ), ΛJ) ∈
          {s : C × (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ)) |
            (exponent s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.sum = (l, m) ∧
            v s.2.1.1 s.2.1.2 ≠ 0 ∧
            τ s.2.2.1.1 (s.2.2.1.2 + Finsupp.single α 1) ≠ 0 ∧
            ∀ y ∈ s.2.2.2, τ y.1 y.2 ≠ 0} :=
        ⟨Prod.ext hsum1 (by show 0 + m_v + m_φ + ΛJ.sum.2 = m; simp [m]),
          hm_v_ne, hm_φ_ne, hΛJ_ne⟩
      refine Finset.mem_biUnion.mpr ⟨(α, m), Finset.mem_product.mpr ⟨hα, hm_mem⟩, ?_⟩
      rw [Set.Finite.mem_toFinset]
      exact ⟨(dd, (ψ.1, m_v), (φ.1, m_φ), ΛJ), hmem_fin, by simp [projLat, hΛJ_fst]⟩
    -- Generic coordinate expansion of `bulkStarTauV` into `IdxFin` + `koszulListConv`
    have hstar_expand : ∀ {J' : Type} [LinearOrder J'] (th : J' → ℤ)
        (τ' : L → (J' →₀ ℕ) → HC)
        (hpar' : ∀ l' m' q, (τ' l' m') q ≠ 0 → (Odd q ↔ Odd (m'.sum fun j e => (e : ℤ) * th j)))
        (v' : L → (J' →₀ ℕ) → Polynomial HC)
        (α' : J') (m' : J' →₀ ℕ) (hm' : ∀ j, Odd (th j) → m' j ≤ 1)
        (hcov : ∀ (dd : C) (ψ φ : L × (J' →₀ ℕ)) (Λ : List (L × (J' →₀ ℕ))),
          (exponent dd, 0) + ψ + φ + Λ.sum = (l, m') →
          v' ψ.1 ψ.2 ≠ 0 →
          ((fourierLeftBulkCoefficient th α' φ.2 : ℤ) : ℂ) •
            τ' φ.1 (φ.2 + Finsupp.single α' 1) ≠ 0 →
          (∀ y ∈ Λ, τ' y.1 y.2 ≠ 0) →
          (dd, ψ.1, φ.1, Λ.map Prod.fst) ∈ Lset)
        (k : ℕ) (o : Fin N),
        b.repr ((bulkStarTauV Y th exponent character b deg B cor τ' v' α' l m').coeff k) o =
          ∑ idx ∈ IdxFin,
            character idx.1.1 * Qc idx.2.2.1 idx.2.2.2 idx.1.1 idx.2.1 o *
              koszulListConv th
                ((fun u => ((bulkDerivSign th α' u : ℤ) : ℂ) * b.repr ((v' idx.1.2.1 u).coeff k) idx.2.2.2) ::
                 (fun u => ((fourierLeftBulkCoefficient th α' u : ℤ) : ℂ) *
                    b.repr (τ' idx.1.2.2.1 (u + Finsupp.single α' 1)) idx.2.2.1) ::
                 ((idx.1.2.2.2.zip (idx.2.1.toMultiset.sort (· ≤ ·))).map
                    fun r => fun u => b.repr (τ' r.1 u) r.2)) m' := by
      intro J' _ th τ' hpar' v' α' m' hm' hcov k o
      -- Helper: finiteness of lists of length `len` summing to `m'`.
      have hfin_ms : ∀ (len : ℕ), {ms : List (J' →₀ ℕ) | ms.length = len ∧ ms.sum = m'}.Finite := by
        intro len
        suffices ∀ (k' : ℕ) (u : J' →₀ ℕ), {ms : List (J' →₀ ℕ) | ms.length = k' ∧ ms.sum = u}.Finite from
          this len m'
        intro k'
        induction k' with
        | zero =>
          intro u
          refine (Set.finite_singleton ([] : List (J' →₀ ℕ))).subset ?_
          rintro ms ⟨hlen, -⟩
          exact Set.mem_singleton_iff.mpr (List.eq_nil_of_length_eq_zero hlen)
        | succ k' ih =>
          intro u
          have hsub : {ms : List (J' →₀ ℕ) | ms.length = k' + 1 ∧ ms.sum = u} ⊆
              ⋃ p ∈ (Finset.antidiagonal u : Set ((J' →₀ ℕ) × (J' →₀ ℕ))),
                (fun t => p.1 :: t) '' {t : List (J' →₀ ℕ) | t.length = k' ∧ t.sum = p.2} := by
            intro ms hms
            cases ms with
            | nil => exact absurd hms.1.symm (Nat.succ_ne_zero _)
            | cons x t =>
              rcases hms with ⟨hlen, hsum_u⟩
              simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
              rw [List.sum_cons] at hsum_u
              refine Set.mem_iUnion₂.mpr ⟨(x, t.sum), ?_, t, ⟨hlen, rfl⟩, rfl⟩
              exact Finset.mem_coe.mpr (Finset.mem_antidiagonal.mpr hsum_u)
          exact ((Finset.finite_toSet (Finset.antidiagonal u)).biUnion fun p _ =>
            (ih p.2).image (fun t => p.1 :: t)).subset hsub
      -- First prove the `finsum` in `bulkStarTauV` has finite support.
      let SType := C × (L × (J' →₀ ℕ)) × (L × (J' →₀ ℕ)) × List (L × (J' →₀ ℕ)) ×
        (Fin N →₀ ℕ) × Fin N × ℕ
      let Fterm : SType → Polynomial HC := fun s =>
        if (exponent s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.1.sum = (l, m') ∧
            (s.2.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.2.1.length then
          (character s.1 * bulkStarCoeff th α' deg s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 *
            ((s.2.2.2.1.zip (s.2.2.2.2.1.toMultiset.sort (· ≤ ·))).map
              fun p => (b.repr (τ' p.1.1 p.1.2)) p.2).prod *
            (((fourierLeftBulkCoefficient th α' s.2.2.1.2 : ℤ) : ℂ) *
              (b.repr (τ' s.2.2.1.1 (s.2.2.1.2 + Finsupp.single α' 1))) s.2.2.2.2.2.1)) •
            Polynomial.monomial s.2.2.2.2.2.2
              (bulkProdOrd Y b (fun t => decide (deg t % 2 = 1)) B cor
                (b s.2.2.2.2.2.1) (decide (deg s.2.2.2.2.2.1 % 2 = 1))
                ((v' s.2.1.1 s.2.1.2).coeff s.2.2.2.2.2.2) s.1 s.2.2.2.2.1)
        else 0
      -- Every nonzero `Fterm s` has `(dd, ψ.1, φ.1, Λ.map Prod.fst) ∈ Lset` and `(ψ.2 :: φ.2 :: Λ.map Prod.snd)` summing to `m'`.
      let buildS (q : LatTuple) (P₁ : Fin N →₀ ℕ) (i₀ : Fin N) (k' : ℕ)
          (ms : List (J' →₀ ℕ)) : SType :=
        match ms with
        | m_v :: m_φ :: ms' => (q.1, (q.2.1, m_v), (q.2.2.1, m_φ), q.2.2.2.zip ms', P₁, i₀, k')
        | _ => (q.1, (q.2.1, 0), (q.2.2.1, 0), [], P₁, i₀, k')
      have hFsupp_blocks :
          {b0 : C × (L × (J' →₀ ℕ)) × (L × (J' →₀ ℕ)) × List (L × (J' →₀ ℕ)) |
            (exponent b0.1, 0) + b0.2.1 + b0.2.2.1 + b0.2.2.2.sum = (l, m') ∧
            v' b0.2.1.1 b0.2.1.2 ≠ 0 ∧
            ((fourierLeftBulkCoefficient th α' b0.2.2.1.2 : ℤ) : ℂ) •
              τ' b0.2.2.1.1 (b0.2.2.1.2 + Finsupp.single α' 1) ≠ 0 ∧
            ∀ y ∈ b0.2.2.2, τ' y.1 y.2 ≠ 0}.Finite := by
        have hsub : {b0 : C × (L × (J' →₀ ℕ)) × (L × (J' →₀ ℕ)) × List (L × (J' →₀ ℕ)) |
              (exponent b0.1, 0) + b0.2.1 + b0.2.2.1 + b0.2.2.2.sum = (l, m') ∧
              v' b0.2.1.1 b0.2.1.2 ≠ 0 ∧
              ((fourierLeftBulkCoefficient th α' b0.2.2.1.2 : ℤ) : ℂ) •
                τ' b0.2.2.1.1 (b0.2.2.1.2 + Finsupp.single α' 1) ≠ 0 ∧
              ∀ y ∈ b0.2.2.2, τ' y.1 y.2 ≠ 0} ⊆
            ⋃ q ∈ (Lset : Set LatTuple),
              (fun ms : List (J' →₀ ℕ) => match ms with
                | m_v :: m_φ :: ms' => (q.1, (q.2.1, m_v), (q.2.2.1, m_φ), q.2.2.2.zip ms')
                | _ => (q.1, (q.2.1, 0), (q.2.2.1, 0), [])) ''
                {ms : List (J' →₀ ℕ) | ms.length = q.2.2.2.length + 2 ∧ ms.sum = m'} := by
          rintro ⟨dd, ψ, φ, Λ⟩ ⟨hsum, hvne, hφne, hΛne⟩
          have hq := hcov dd ψ φ Λ hsum hvne hφne hΛne
          refine Set.mem_iUnion₂.mpr ⟨(dd, ψ.1, φ.1, Λ.map Prod.fst), hq,
            ψ.2 :: φ.2 :: Λ.map Prod.snd, ?_, ?_⟩
          · refine ⟨by simp, ?_⟩
            have h2 : ψ.2 + φ.2 + Λ.sum.2 = m' := by
              have := congrArg Prod.snd hsum; simpa using this
            rw [List.sum_cons, List.sum_cons, bulkListSum_snd, ← add_assoc, h2]
          · have hzip_fs : ∀ L' : List (L × (J' →₀ ℕ)), (L'.map Prod.fst).zip (L'.map Prod.snd) = L' :=
              fun L' => by induction L' with | nil => rfl | cons x xs ih => exact congrArg (x :: ·) ih
            simp [hzip_fs]
        exact ((Finset.finite_toSet Lset).biUnion fun q _ =>
          (hfin_ms (q.2.2.2.length + 2)).image _).subset hsub
      have hFfin : (Function.support Fterm).Finite := by
        obtain ⟨Kdeg, hKdeg⟩ := (hFsupp_blocks.image fun b0 => (v' b0.2.1.1 b0.2.1.2).natDegree).bddAbove
        have hsub : Function.support Fterm ⊆
            ⋃ b0 ∈ hFsupp_blocks.toFinset,
              (fun r : (Fin N →₀ ℕ) × Fin N × ℕ =>
                (b0.1, b0.2.1, b0.2.2.1, b0.2.2.2, r.1, r.2.1, r.2.2)) ''
                ((Pset b0.2.2.2.length : Set (Fin N →₀ ℕ)) ×ˢ
                  (Set.univ ×ˢ Set.Iic Kdeg)) := by
          rintro ⟨dd, ψ, φ, Λ, P₁, i₀, k'⟩ hs
          rw [Function.mem_support] at hs
          dsimp only [Fterm] at hs
          have hc : (exponent dd, 0) + ψ + φ + Λ.sum = (l, m') ∧
              (P₁.toMultiset.sort (· ≤ ·)).length = Λ.length := by
            by_contra hc; exact hs (ite_eq_right hc)
          rw [ite_eq_left hc] at hs
          have hsc := left_ne_zero_of_smul hs
          have hmo := right_ne_zero_of_smul hs
          have hvco : (v' ψ.1 ψ.2).coeff k' ≠ 0 := fun h0 => hmo (by
            rw [h0, bulkProdOrd_eq_zero_of_right_zero Y b deg B cor hIn, map_zero])
          have hvne : v' ψ.1 ψ.2 ≠ 0 := fun h0 => hvco (by rw [h0, Polynomial.coeff_zero])
          have hφne : ((fourierLeftBulkCoefficient th α' φ.2 : ℤ) : ℂ) •
              τ' φ.1 (φ.2 + Finsupp.single α' 1) ≠ 0 := by
            have h1 := right_ne_zero_of_mul hsc
            intro h0; apply h1
            have hrep0 := congrArg (fun x : HC => b.repr x i₀) h0
            rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.zero_apply] at hrep0
            exact hrep0
          have hΛne : ∀ y ∈ Λ, τ' y.1 y.2 ≠ 0 := by
            have hprod := right_ne_zero_of_mul (left_ne_zero_of_mul hsc)
            intro y hy h0
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hy
            have hli : idx < (Λ.zip (P₁.toMultiset.sort (· ≤ ·))).length := by
              rw [List.length_zip, hc.2, min_self]; exact hidx
            have hmem : (Λ[idx]'hidx, (P₁.toMultiset.sort (· ≤ ·))[idx]'(hc.2.symm ▸ hidx)) ∈
                Λ.zip (P₁.toMultiset.sort (· ≤ ·)) := by
              have hget : (Λ.zip (P₁.toMultiset.sort (· ≤ ·)))[idx]'hli =
                  (Λ[idx]'hidx, (P₁.toMultiset.sort (· ≤ ·))[idx]'(hc.2.symm ▸ hidx)) := List.getElem_zip
              rw [← hget]; exact List.getElem_mem hli
            apply hprod
            refine List.prod_eq_zero (List.mem_map.mpr ⟨_, hmem, ?_⟩)
            rw [h0, map_zero, Finsupp.zero_apply]
          have hb0_mem : (dd, ψ, φ, Λ) ∈ hFsupp_blocks.toFinset :=
            (Set.Finite.mem_toFinset _).mpr ⟨hc.1, hvne, hφne, hΛne⟩
          refine Set.mem_iUnion₂.mpr ⟨(dd, ψ, φ, Λ), hb0_mem, (P₁, i₀, k'), ?_, rfl⟩
          refine ⟨(hPset_mem _ _).mpr hc.2, Set.mem_univ _, ?_⟩
          exact (Polynomial.le_natDegree_of_ne_zero hvco).trans
            (hKdeg (Set.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).mp hb0_mem)))
        exact ((Finset.finite_toSet _).biUnion fun b0 _ =>
          (((Finset.finite_toSet _).prod (Set.finite_univ.prod (Set.finite_Iic Kdeg))).image _)).subset hsub
      -- Apply the additive map `p ↦ b.repr (p.coeff k) o` to `bulkStarTauV`.
      let Φ : Polynomial HC →+ ℂ :=
        (Finsupp.applyAddHom o).comp (b.repr.toLinearMap.toAddMonoidHom.comp
          (Polynomial.lcoeff HC k).toAddMonoidHom)
      have hΦ : ∀ p : Polynomial HC, Φ p = b.repr (p.coeff k) o := fun _ => rfl
      rw [show b.repr ((bulkStarTauV Y th exponent character b deg B cor τ' v' α' l m').coeff k) o =
          Φ (bulkStarTauV Y th exponent character b deg B cor τ' v' α' l m') from rfl,
        bulkStarTauV_def]
      change Φ (∑ᶠ s, Fterm s) = _
      rw [Φ.map_finsum hFfin]
      -- Restrict to `k' = k` and expand `bulkProdOrd` in basis `b t`, then reindex to `IdxFin × List (J' →₀ ℕ)`.
      let Gidx (idx : LatTuple × (Fin N →₀ ℕ) × Fin N × Fin N) (ms : List (J' →₀ ℕ)) : ℂ :=
        if ms.length = idx.1.2.2.2.length + 2 ∧ ms.sum = m' then
          character idx.1.1 * Qc idx.2.2.1 idx.2.2.2 idx.1.1 idx.2.1 o *
            (((bulkKoszulSign th ((ms.flatMap fun u => u.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
              ((ms.zip
                ((fun u => ((bulkDerivSign th α' u : ℤ) : ℂ) * b.repr ((v' idx.1.2.1 u).coeff k) idx.2.2.2) ::
                 (fun u => ((fourierLeftBulkCoefficient th α' u : ℤ) : ℂ) *
                    b.repr (τ' idx.1.2.2.1 (u + Finsupp.single α' 1)) idx.2.2.1) ::
                 ((idx.1.2.2.2.zip (idx.2.1.toMultiset.sort (· ≤ ·))).map
                    fun r => fun u => b.repr (τ' r.1 u) r.2))).map
                fun r => r.2 r.1).prod)
        else 0
      -- Rewrite RHS using `koszulListConv_eq_sum_lists`
      have hRHS_eq : (∑ idx ∈ IdxFin,
            character idx.1.1 * Qc idx.2.2.1 idx.2.2.2 idx.1.1 idx.2.1 o *
              koszulListConv th
                ((fun u => ((bulkDerivSign th α' u : ℤ) : ℂ) * b.repr ((v' idx.1.2.1 u).coeff k) idx.2.2.2) ::
                 (fun u => ((fourierLeftBulkCoefficient th α' u : ℤ) : ℂ) *
                    b.repr (τ' idx.1.2.2.1 (u + Finsupp.single α' 1)) idx.2.2.1) ::
                 ((idx.1.2.2.2.zip (idx.2.1.toMultiset.sort (· ≤ ·))).map
                    fun r => fun u => b.repr (τ' r.1 u) r.2)) m') =
          ∑ idx ∈ IdxFin, ∑ᶠ ms : List (J' →₀ ℕ), Gidx idx ms := by
        refine Finset.sum_congr rfl fun idx hidx => ?_
        have hlen_idx : (idx.2.1.toMultiset.sort (· ≤ ·)).length = idx.1.2.2.2.length :=
          ((hIdx_mem _ _ _ _).mp hidx).2
        rw [koszulListConv_eq_sum_lists th _ m' hm', ← smul_eq_mul, smul_finsum]
        refine finsum_congr fun ms => ?_
        dsimp only [Gidx]
        have hlen_list : ((fun u => ((bulkDerivSign th α' u : ℤ) : ℂ) * b.repr ((v' idx.1.2.1 u).coeff k) idx.2.2.2) ::
            (fun u => ((fourierLeftBulkCoefficient th α' u : ℤ) : ℂ) *
              b.repr (τ' idx.1.2.2.1 (u + Finsupp.single α' 1)) idx.2.2.1) ::
            ((idx.1.2.2.2.zip (idx.2.1.toMultiset.sort (· ≤ ·))).map
              fun r => fun u => b.repr (τ' r.1 u) r.2)).length = idx.1.2.2.2.length + 2 := by
          simp [List.length_zip, hlen_idx]
        rw [hlen_list]
        by_cases hcond : ms.length = idx.1.2.2.2.length + 2 ∧ ms.sum = m'
        · rw [ite_eq_left hcond, ite_eq_left hcond, smul_eq_mul]
        · rw [ite_eq_right hcond, ite_eq_right hcond, smul_zero]
      rw [hRHS_eq]
      -- Swap `∑ idx ∈ IdxFin, ∑ᶠ ms` to `∑ᶠ (idx, ms)` restricted to `IdxFin`, and compare with `∑ᶠ s, Φ (Fterm s)`.
      let Z := C × (L × (J' →₀ ℕ)) × (L × (J' →₀ ℕ)) × List (L × (J' →₀ ℕ)) × (Fin N →₀ ℕ) × Fin N
      let ιZ : Z → SType := fun z => (z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2, k)
      have hιZ_inj : Function.Injective ιZ := by
        rintro ⟨a1, a2, a3, a4, a5, a6⟩ ⟨b1, b2, b3, b4, b5, b6⟩ h
        simp only [ιZ] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := h; rfl
      rw [finsum_eq_finsum_comp_of_support ιZ hιZ_inj (fun s => Φ (Fterm s)) ?_]
      swap
      · rintro ⟨dd, ψ, φ, Λ, P₁, i₀, k'⟩ hne
        have hk' : k' = k := by
          by_contra hk'
          apply hne
          dsimp only [Fterm]
          by_cases hc : (exponent dd, 0) + ψ + φ + Λ.sum = (l, m') ∧
              (P₁.toMultiset.sort (· ≤ ·)).length = Λ.length
          · rw [ite_eq_left hc, hΦ, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_monomial,
              Finsupp.single_eq_of_ne (Ne.symm hk'), smul_zero, map_zero, Finsupp.zero_apply]
          · rw [ite_eq_right hc]; exact map_zero Φ
        exact ⟨(dd, ψ, φ, Λ, P₁, i₀), by dsimp only [ιZ]; rw [hk']⟩
      -- Map `IdxFin` + `ms` bijectively to `Z × Fin N`.
      have hGfin : ∀ idx ∈ IdxFin, (Function.support (Gidx idx)).Finite := fun idx _ =>
        (hfin_ms (idx.1.2.2.2.length + 2)).subset fun ms hms => by
          by_contra hc; exact hms (ite_eq_right hc)
      -- Rewrite LHS as `∑ᶠ z : Z, ∑ t : Fin N, Hzt (z, t)` and RHS as `∑ idx ∈ IdxFin, ∑ᶠ ms, Gidx idx ms`.
      let Hzt : Z × Fin N → ℂ := fun zt =>
        let z := zt.1; let t := zt.2
        if (exponent z.1, 0) + z.2.1 + z.2.2.1 + z.2.2.2.1.sum = (l, m') ∧
            (z.2.2.2.2.1.toMultiset.sort (· ≤ ·)).length = z.2.2.2.1.length then
          character z.1 * Qc z.2.2.2.2.2 t z.1 z.2.2.2.2.1 o *
            (bulkStarCoeff th α' deg z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 *
              ((z.2.2.2.1.zip (z.2.2.2.2.1.toMultiset.sort (· ≤ ·))).map
                fun r => (b.repr (τ' r.1.1 r.1.2)) r.2).prod *
              (((fourierLeftBulkCoefficient th α' z.2.2.1.2 : ℤ) : ℂ) *
                (b.repr (τ' z.2.2.1.1 (z.2.2.1.2 + Finsupp.single α' 1))) z.2.2.2.2.2) *
              b.repr ((v' z.2.1.1 z.2.1.2).coeff k) t)
        else 0
      have hLHS_zt : (∑ᶠ z : Z, Φ (Fterm (ιZ z))) = ∑ᶠ z : Z, ∑ t : Fin N, Hzt (z, t) := by
        refine finsum_congr fun z => ?_
        obtain ⟨dd, ψ, φ, Λ, P₁, i₀⟩ := z
        dsimp only [ιZ, Fterm, Hzt]
        by_cases hc : (exponent dd, 0) + ψ + φ + Λ.sum = (l, m') ∧
            (P₁.toMultiset.sort (· ≤ ·)).length = Λ.length
        · rw [ite_eq_left hc, hΦ, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_monomial,
            Finsupp.single_eq_same,
            map_smul, Finsupp.smul_apply, smul_eq_mul,
            bulkProdOrd_right_sum Y B cor hIn b _ (b i₀) _ ((v' ψ.1 ψ.2).coeff k) dd P₁,
            map_sum, Finsupp.finsetSum_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [ite_eq_left hc, map_smul, Finsupp.smul_apply, smul_eq_mul]
          dsimp only [Qc]; ring
        · rw [ite_eq_right hc, map_zero]
          exact (Finset.sum_eq_zero fun t _ => ite_eq_right hc).symm
      rw [hLHS_zt]
      have hHzt_fin : (Function.support Hzt).Finite := by
        have hsub : Function.support Hzt ⊆
            (⋃ b0 ∈ hFsupp_blocks.toFinset,
              (fun r : (Fin N →₀ ℕ) × Fin N × Fin N =>
                ((b0.1, b0.2.1, b0.2.2.1, b0.2.2.2, r.1, r.2.1), r.2.2)) ''
                ((Pset b0.2.2.2.length : Set (Fin N →₀ ℕ)) ×ˢ Set.univ)) := by
          rintro ⟨⟨dd, ψ, φ, Λ, P₁, i₀⟩, t⟩ hne
          rw [Function.mem_support] at hne
          dsimp only [Hzt] at hne
          have hc : (exponent dd, 0) + ψ + φ + Λ.sum = (l, m') ∧
              (P₁.toMultiset.sort (· ≤ ·)).length = Λ.length := by
            by_contra hc; exact hne (ite_eq_right hc)
          rw [ite_eq_left hc] at hne
          have h1 := right_ne_zero_of_mul hne
          have hvco := right_ne_zero_of_mul h1
          have hvne : v' ψ.1 ψ.2 ≠ 0 := fun h0 => hvco (by rw [h0, Polynomial.coeff_zero, map_zero, Finsupp.zero_apply])
          have h2 := left_ne_zero_of_mul h1
          have hφne : ((fourierLeftBulkCoefficient th α' φ.2 : ℤ) : ℂ) •
              τ' φ.1 (φ.2 + Finsupp.single α' 1) ≠ 0 := by
            intro h0; apply right_ne_zero_of_mul h2
            have hrep0 := congrArg (fun x : HC => b.repr x i₀) h0
            rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.zero_apply] at hrep0
            exact hrep0
          have hΛne : ∀ y ∈ Λ, τ' y.1 y.2 ≠ 0 := by
            have hprod := right_ne_zero_of_mul (left_ne_zero_of_mul h2)
            intro y hy h0
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hy
            have hli : idx < (Λ.zip (P₁.toMultiset.sort (· ≤ ·))).length := by
              rw [List.length_zip, hc.2, min_self]; exact hidx
            have hmem : (Λ[idx]'hidx, (P₁.toMultiset.sort (· ≤ ·))[idx]'(hc.2.symm ▸ hidx)) ∈
                Λ.zip (P₁.toMultiset.sort (· ≤ ·)) := by
              have hget : (Λ.zip (P₁.toMultiset.sort (· ≤ ·)))[idx]'hli =
                  (Λ[idx]'hidx, (P₁.toMultiset.sort (· ≤ ·))[idx]'(hc.2.symm ▸ hidx)) := List.getElem_zip
              rw [← hget]; exact List.getElem_mem hli
            apply hprod
            refine List.prod_eq_zero (List.mem_map.mpr ⟨_, hmem, ?_⟩)
            rw [h0, map_zero, Finsupp.zero_apply]
          have hb0_mem : (dd, ψ, φ, Λ) ∈ hFsupp_blocks.toFinset :=
            (Set.Finite.mem_toFinset _).mpr ⟨hc.1, hvne, hφne, hΛne⟩
          exact Set.mem_iUnion₂.mpr ⟨(dd, ψ, φ, Λ), hb0_mem, (P₁, i₀, t),
            ⟨(hPset_mem _ _).mpr hc.2, Set.mem_univ _⟩, rfl⟩
        exact ((Finset.finite_toSet _).biUnion fun b0 _ =>
          (((Finset.finite_toSet _).prod Set.finite_univ).image _)).subset hsub
      -- Collapse both sides to `finsum` over `Z × Fin N`.
      have hLHS_pair : (∑ᶠ z : Z, ∑ t : Fin N, Hzt (z, t)) = ∑ᶠ zt : Z × Fin N, Hzt zt := by
        rw [finsum_curry Hzt hHzt_fin]
        refine finsum_congr fun z => (finsum_eq_sum_of_fintype _).symm
      rw [hLHS_pair]
      -- Now rewrite RHS as `∑ᶠ p : IdxType × List (J' →₀ ℕ), pack p` without invoking `Fintype` on `IdxFin`.
      let IdxType := LatTuple × (Fin N →₀ ℕ) × Fin N × Fin N
      let pack : IdxType × List (J' →₀ ℕ) → ℂ := fun p => if p.1 ∈ IdxFin then Gidx p.1 p.2 else 0
      have hpack_fin : (Function.support pack).Finite := by
        have hsub : Function.support pack ⊆
            ⋃ idx ∈ (IdxFin : Set IdxType),
              (fun ms => (idx, ms)) '' Function.support (Gidx idx) := by
          rintro ⟨idx, ms⟩ h
          rw [Function.mem_support] at h
          dsimp only [pack] at h
          have hmem : idx ∈ IdxFin := by
            by_contra hnot; exact h (ite_eq_right hnot)
          rw [ite_eq_left hmem] at h
          exact Set.mem_iUnion₂.mpr ⟨idx, hmem, ms, h, rfl⟩
        exact ((Finset.finite_toSet IdxFin).biUnion fun idx hidx =>
          (hGfin idx hidx).image _).subset hsub
      have hRHS_pack : (∑ idx ∈ IdxFin, ∑ᶠ ms : List (J' →₀ ℕ), Gidx idx ms) =
          ∑ᶠ p : IdxType × List (J' →₀ ℕ), pack p := by
        rw [finsum_curry pack hpack_fin]
        have hsupp_idx : Function.support (fun idx : IdxType => ∑ᶠ ms, pack (idx, ms)) ⊆ ↑IdxFin := by
          intro idx hne
          rw [Function.mem_support] at hne
          by_contra hnot
          apply hne
          refine finsum_eq_zero_of_forall_eq_zero fun ms => ite_eq_right hnot
        rw [finsum_eq_sum_of_support_subset _ hsupp_idx]
        refine Finset.sum_congr rfl fun idx hidx => finsum_congr fun ms => ?_
        exact (ite_eq_left hidx).symm
      rw [hRHS_pack]
      let S_L : Finset (Z × Fin N) := hHzt_fin.toFinset
      let S_R : Finset (IdxType × List (J' →₀ ℕ)) := hpack_fin.toFinset
      rw [finsum_eq_sum_of_support_subset Hzt (s := S_L) (fun x hx => Finset.mem_coe.mpr (hHzt_fin.mem_toFinset.mpr hx)),
        finsum_eq_sum_of_support_subset pack (s := S_R) (fun x hx => Finset.mem_coe.mpr (hpack_fin.mem_toFinset.mpr hx))]
      let bwd : IdxType × List (J' →₀ ℕ) → Z × Fin N := fun p =>
        match p.2 with
        | m_v :: m_φ :: ms' =>
          ((p.1.1.1, (p.1.1.2.1, m_v), (p.1.1.2.2.1, m_φ),
            p.1.1.2.2.2.zip ms', p.1.2.1, p.1.2.2.1), p.1.2.2.2)
        | _ => ((p.1.1.1, (p.1.1.2.1, 0), (p.1.1.2.2.1, 0), [], p.1.2.1, p.1.2.2.1), p.1.2.2.2)
      -- Check that `Hzt (bwd p) = pack p` for `p ∈ S_R` and `bwd` gives a bijection `S_R → S_L`!
      have hval_match : ∀ (dd : C) (ψ φ : L × (J' →₀ ℕ)) (Λ : List (L × (J' →₀ ℕ)))
          (P₁ : Fin N →₀ ℕ) (i₀ t : Fin N),
          (exponent dd, 0) + ψ + φ + Λ.sum = (l, m') →
          (P₁.toMultiset.sort (· ≤ ·)).length = Λ.length →
          Hzt ((dd, ψ, φ, Λ, P₁, i₀), t) =
            Gidx ((dd, ψ.1, φ.1, Λ.map Prod.fst), P₁, i₀, t)
              (ψ.2 :: φ.2 :: Λ.map Prod.snd) := by
        intro dd ψ φ Λ P₁ i₀ t hsum hlen
        have hlen_ms : (ψ.2 :: φ.2 :: Λ.map Prod.snd).length = (Λ.map Prod.fst).length + 2 := by
          simp
        have hsum_ms : (ψ.2 :: φ.2 :: Λ.map Prod.snd).sum = m' := by
          have h2 : ψ.2 + φ.2 + Λ.sum.2 = m' := by
            have := congrArg Prod.snd hsum; simpa using this
          rw [List.sum_cons, List.sum_cons, bulkListSum_snd, ← add_assoc, h2]
        dsimp only [Hzt, Gidx]
        rw [ite_eq_left ⟨hsum, hlen⟩, ite_eq_left ⟨hlen_ms, hsum_ms⟩]
        have hflat : ((ψ.2 :: φ.2 :: Λ.map Prod.snd).flatMap fun u => u.toMultiset.sort (· ≤ ·)) =
            ((ψ :: φ :: Λ).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)) := by
          simp [List.flatMap_cons, List.flatMap_map]
        have hzip_prod : (((Λ.map Prod.snd).zip
              (((Λ.map Prod.fst).zip (P₁.toMultiset.sort (· ≤ ·))).map
                fun r => fun u => b.repr (τ' r.1 u) r.2)).map
              fun r => r.2 r.1).prod =
            ((Λ.zip (P₁.toMultiset.sort (· ≤ ·))).map fun r => b.repr (τ' r.1.1 r.1.2) r.2).prod := by
          congr 1
          refine List.ext_getElem ?_ ?_
          · simp [List.length_zip, hlen]
          · intro idx h1 h2
            simp only [List.getElem_map, List.getElem_zip]
        rw [List.zip_cons_cons, List.zip_cons_cons, List.map_cons, List.map_cons,
          List.prod_cons, List.prod_cons, hflat, hzip_prod,
          bulkStarCoeff_def, bulkStarSignIn_def]
        by_cases hprod : ((Λ.zip (P₁.toMultiset.sort (· ≤ ·))).map fun r => b.repr (τ' r.1.1 r.1.2) r.2).prod = 0
        · rw [hprod]; ring
        · have hcan := hcancel_odd th τ' hpar' α' Λ P₁ hlen hprod
          have hmul : (((bulkDerivSign th α' ψ.2 : ℤ) : ℂ) *
              ((Λ.map fun y => ((bulkDerivSign th α' y.2 : ℤ) : ℂ)).prod)) *
              (-1 : ℂ) ^ (if Odd (th α') then
                bulkOddExp (fun r => if decide (deg r % 2 = 1) then (1 : ℤ) else 0) P₁ else 0) =
              ((bulkDerivSign th α' ψ.2 : ℤ) : ℂ) := by
            rw [mul_assoc, hcan, mul_one]
          rw [mul_assoc (((bulkKoszulSign th _ : ℤ) : ℂ)), hmul]
          ring
      -- Also note: `Lset` elements all satisfy `exponent dd + l_v + l_φ + ls.sum = l`!
      have hLset_sum : ∀ q ∈ Lset, exponent q.1 + q.2.1 + q.2.2.1 + q.2.2.2.sum = l := by
        intro q hq
        obtain ⟨am, -, hq'⟩ := Finset.mem_biUnion.mp hq
        rw [Set.Finite.mem_toFinset] at hq'
        obtain ⟨s, hs, rfl⟩ := hq'
        have h1 : exponent s.1 + s.2.1.1 + s.2.2.1.1 + s.2.2.2.sum.1 = l :=
          congrArg Prod.fst hs.1
        have hfst : ∀ L' : List (L × (J →₀ ℕ)), L'.sum.1 = (L'.map Prod.fst).sum := by
          intro L'; induction L' with | nil => rfl | cons x xs ih => exact congrArg (x.1 + ·) ih
        dsimp only [projLat]
        rw [← hfst]; exact h1
      -- Now use `Finset.sum_bij` with `bwd` from `S_R` to `S_L` (flipping `symm`).
      have hzip_sum1 : ∀ (ls : List L) (ms' : List (J' →₀ ℕ)), ls.length = ms'.length →
          (ls.zip ms').sum.1 = ls.sum ∧ (ls.zip ms').sum.2 = ms'.sum := by
        intro ls ms' hlen
        induction ls generalizing ms' with
        | nil => cases ms' with | nil => exact ⟨rfl, rfl⟩ | cons _ _ => simp at hlen
        | cons x xs ih =>
          cases ms' with
          | nil => simp at hlen
          | cons y ys =>
            obtain ⟨h1, h2⟩ := ih ys (by simpa using hlen)
            exact ⟨congrArg (x + ·) h1, congrArg (y + ·) h2⟩
      have hzip_fst : ∀ (ls : List L) (ms' : List (J' →₀ ℕ)), ls.length = ms'.length →
          (ls.zip ms').map Prod.fst = ls := by
        intro ls ms' hlen
        induction ls generalizing ms' with
        | nil => cases ms' with | nil => rfl | cons _ _ => simp at hlen
        | cons x xs ih =>
          cases ms' with
          | nil => simp at hlen
          | cons y ys => exact congrArg (x :: ·) (ih ys (by simpa using hlen))
      have hzip_snd : ∀ (ls : List L) (ms' : List (J' →₀ ℕ)), ls.length = ms'.length →
          (ls.zip ms').map Prod.snd = ms' := by
        intro ls ms' hlen
        induction ls generalizing ms' with
        | nil => cases ms' with | nil => rfl | cons _ _ => simp at hlen
        | cons x xs ih =>
          cases ms' with
          | nil => simp at hlen
          | cons y ys => exact congrArg (y :: ·) (ih ys (by simpa using hlen))
      symm
      refine Finset.sum_bij (fun p _ => bwd p) ?_ ?_ ?_ ?_
      · -- `bwd p ∈ S_L` for `p ∈ S_R`
        intro p hp
        have hpne : pack p ≠ 0 := (Set.Finite.mem_toFinset _).mp hp
        obtain ⟨idx, ms⟩ := p
        have hidx : idx ∈ IdxFin := by by_contra hnot; exact hpne (ite_eq_right hnot)
        have hgne : Gidx idx ms ≠ 0 := by rwa [show pack (idx, ms) = Gidx idx ms from ite_eq_left hidx] at hpne
        have hcond : ms.length = idx.1.2.2.2.length + 2 ∧ ms.sum = m' := by
          by_contra hc; exact hgne (ite_eq_right hc)
        rcases ms with _ | ⟨m_v, _ | ⟨m_φ, ms'⟩⟩
        · simp at hcond
        · simp at hcond
        · have hlen_ms' : idx.1.2.2.2.length = ms'.length := by simp at hcond; omega
          have ⟨hidxL, hidxP⟩ := (hIdx_mem _ _ _ _).mp hidx
          have ⟨hz1, hz2⟩ := hzip_sum1 idx.1.2.2.2 ms' hlen_ms'
          have hsum_bwd : (exponent idx.1.1, 0) + (idx.1.2.1, m_v) + (idx.1.2.2.1, m_φ) +
              (idx.1.2.2.2.zip ms').sum = (l, m') := by
            refine Prod.ext ?_ ?_
            · show exponent idx.1.1 + idx.1.2.1 + idx.1.2.2.1 + (idx.1.2.2.2.zip ms').sum.1 = l
              rw [hz1]; exact hLset_sum idx.1 hidxL
            · show 0 + m_v + m_φ + (idx.1.2.2.2.zip ms').sum.2 = m'
              rw [hz2, zero_add, add_assoc]
              simpa [List.sum_cons] using hcond.2
          have hlen_bwd : (idx.2.1.toMultiset.sort (· ≤ ·)).length = (idx.1.2.2.2.zip ms').length := by
            rw [List.length_zip, hlen_ms', min_self, ← hlen_ms', hidxP]
          have hval := hval_match idx.1.1 (idx.1.2.1, m_v) (idx.1.2.2.1, m_φ)
            (idx.1.2.2.2.zip ms') idx.2.1 idx.2.2.1 idx.2.2.2 hsum_bwd hlen_bwd
          rw [hzip_fst _ _ hlen_ms', hzip_snd _ _ hlen_ms'] at hval
          rw [Set.Finite.mem_toFinset, Function.mem_support]
          change Hzt (bwd (idx, m_v :: m_φ :: ms')) ≠ 0
          dsimp only [bwd]
          rw [hval]
          exact hgne
      · -- injectivity of `bwd` on `S_R`
        intro p₁ hp₁ p₂ hp₂ heq
        have hp₁ne : pack p₁ ≠ 0 := (Set.Finite.mem_toFinset _).mp hp₁
        have hp₂ne : pack p₂ ≠ 0 := (Set.Finite.mem_toFinset _).mp hp₂
        obtain ⟨idx₁, ms₁⟩ := p₁
        obtain ⟨idx₂, ms₂⟩ := p₂
        have hidx₁ : idx₁ ∈ IdxFin := by by_contra hnot; exact hp₁ne (ite_eq_right hnot)
        have hidx₂ : idx₂ ∈ IdxFin := by by_contra hnot; exact hp₂ne (ite_eq_right hnot)
        have hg₁ : Gidx idx₁ ms₁ ≠ 0 := by rwa [show pack (idx₁, ms₁) = Gidx idx₁ ms₁ from ite_eq_left hidx₁] at hp₁ne
        have hg₂ : Gidx idx₂ ms₂ ≠ 0 := by rwa [show pack (idx₂, ms₂) = Gidx idx₂ ms₂ from ite_eq_left hidx₂] at hp₂ne
        have hc₁ : ms₁.length = idx₁.1.2.2.2.length + 2 ∧ ms₁.sum = m' := by
          by_contra hc; exact hg₁ (ite_eq_right hc)
        have hc₂ : ms₂.length = idx₂.1.2.2.2.length + 2 ∧ ms₂.sum = m' := by
          by_contra hc; exact hg₂ (ite_eq_right hc)
        rcases ms₁ with _ | ⟨mv₁, _ | ⟨mφ₁, ms₁'⟩⟩
        · simp at hc₁
        · simp at hc₁
        · rcases ms₂ with _ | ⟨mv₂, _ | ⟨mφ₂, ms₂'⟩⟩
          · simp at hc₂
          · simp at hc₂
          · have hlen₁ : idx₁.1.2.2.2.length = ms₁'.length := by simp at hc₁; omega
            have hlen₂ : idx₂.1.2.2.2.length = ms₂'.length := by simp at hc₂; omega
            dsimp only [bwd] at heq
            have h1 := congrArg (fun x : Z × Fin N => x.1.1) heq
            have h2 := congrArg (fun x : Z × Fin N => x.1.2.1) heq
            have h3 := congrArg (fun x : Z × Fin N => x.1.2.2.1) heq
            have h4 := congrArg (fun x : Z × Fin N => x.1.2.2.2.1) heq
            have h5 := congrArg (fun x : Z × Fin N => x.1.2.2.2.2.1) heq
            have h6 := congrArg (fun x : Z × Fin N => x.1.2.2.2.2.2) heq
            have h7 := congrArg (fun x : Z × Fin N => x.2) heq
            dsimp only at h1 h2 h3 h4 h5 h6 h7
            have hls : idx₁.1.2.2.2 = idx₂.1.2.2.2 := by
              rw [← hzip_fst _ _ hlen₁, ← hzip_fst _ _ hlen₂, h4]
            have hms : ms₁' = ms₂' := by
              rw [← hzip_snd _ _ hlen₁, ← hzip_snd _ _ hlen₂, h4]
            have hidx_eq : idx₁ = idx₂ :=
              Prod.ext (Prod.ext h1 (Prod.ext (Prod.mk.inj h2).1
                (Prod.ext (Prod.mk.inj h3).1 hls)))
                (Prod.ext h5 (Prod.ext h6 h7))
            refine Prod.ext hidx_eq ?_
            dsimp only
            rw [(Prod.mk.inj h2).2, (Prod.mk.inj h3).2, hms]
      · -- surjectivity of `bwd` onto `S_L`
        intro zt hzt
        have hne : Hzt zt ≠ 0 := (Set.Finite.mem_toFinset _).mp hzt
        obtain ⟨⟨dd, ψ, φ, Λ, P₁, i₀⟩, t⟩ := zt
        dsimp only [Hzt] at hne
        have hc : (exponent dd, 0) + ψ + φ + Λ.sum = (l, m') ∧
            (P₁.toMultiset.sort (· ≤ ·)).length = Λ.length := by
          by_contra hc; exact hne (ite_eq_right hc)
        rw [ite_eq_left hc] at hne
        have h1 := right_ne_zero_of_mul hne
        have hvco := right_ne_zero_of_mul h1
        have hvne : v' ψ.1 ψ.2 ≠ 0 := fun h0 => hvco (by rw [h0, Polynomial.coeff_zero, map_zero, Finsupp.zero_apply])
        have h2 := left_ne_zero_of_mul h1
        have hφne : ((fourierLeftBulkCoefficient th α' φ.2 : ℤ) : ℂ) •
            τ' φ.1 (φ.2 + Finsupp.single α' 1) ≠ 0 := by
          intro h0; apply right_ne_zero_of_mul h2
          have hrep0 := congrArg (fun x : HC => b.repr x i₀) h0
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.zero_apply] at hrep0
          exact hrep0
        have hΛne : ∀ y ∈ Λ, τ' y.1 y.2 ≠ 0 := by
          have hprod := right_ne_zero_of_mul (left_ne_zero_of_mul h2)
          intro y hy h0
          obtain ⟨j', hj', rfl⟩ := List.mem_iff_getElem.mp hy
          have hli : j' < (Λ.zip (P₁.toMultiset.sort (· ≤ ·))).length := by
            rw [List.length_zip, hc.2, min_self]; exact hj'
          have hmem : (Λ[j']'hj', (P₁.toMultiset.sort (· ≤ ·))[j']'(hc.2.symm ▸ hj')) ∈
              Λ.zip (P₁.toMultiset.sort (· ≤ ·)) := by
            have hget : (Λ.zip (P₁.toMultiset.sort (· ≤ ·)))[j']'hli =
                (Λ[j']'hj', (P₁.toMultiset.sort (· ≤ ·))[j']'(hc.2.symm ▸ hj')) := List.getElem_zip
            rw [← hget]; exact List.getElem_mem hli
          apply hprod
          refine List.prod_eq_zero (List.mem_map.mpr ⟨_, hmem, ?_⟩)
          rw [h0, map_zero, Finsupp.zero_apply]
        have hq : (dd, ψ.1, φ.1, Λ.map Prod.fst) ∈ Lset := hcov dd ψ φ Λ hc.1 hvne hφne hΛne
        have hidx : ((dd, ψ.1, φ.1, Λ.map Prod.fst), P₁, i₀, t) ∈ IdxFin :=
          (hIdx_mem _ _ _ _).mpr ⟨hq, by simp [hc.2]⟩
        refine ⟨(((dd, ψ.1, φ.1, Λ.map Prod.fst), P₁, i₀, t), ψ.2 :: φ.2 :: Λ.map Prod.snd), ?_, ?_⟩
        · rw [Set.Finite.mem_toFinset, Function.mem_support]
          show pack _ ≠ 0
          rw [show pack (((dd, ψ.1, φ.1, Λ.map Prod.fst), P₁, i₀, t), ψ.2 :: φ.2 :: Λ.map Prod.snd) =
            Gidx _ _ from ite_eq_left hidx]
          rw [← hval_match dd ψ φ Λ P₁ i₀ t hc.1 hc.2]
          dsimp only [Hzt]; rw [ite_eq_left hc]; exact hne
        · dsimp only [bwd]
          have hzip_fs : ∀ L' : List (L × (J' →₀ ℕ)), (L'.map Prod.fst).zip (L'.map Prod.snd) = L' :=
            fun L' => by induction L' with | nil => rfl | cons x xs ih => exact congrArg (x :: ·) ih
          simp [hzip_fs]
      · -- value agreement `pack p = Hzt (bwd p)` for `p ∈ S_R`
        intro p hp
        have hpne : pack p ≠ 0 := (Set.Finite.mem_toFinset _).mp hp
        obtain ⟨idx, ms⟩ := p
        have hidx : idx ∈ IdxFin := by by_contra hnot; exact hpne (ite_eq_right hnot)
        have hgne : Gidx idx ms ≠ 0 := by rwa [show pack (idx, ms) = Gidx idx ms from ite_eq_left hidx] at hpne
        have hcond : ms.length = idx.1.2.2.2.length + 2 ∧ ms.sum = m' := by
          by_contra hc; exact hgne (ite_eq_right hc)
        rcases ms with _ | ⟨m_v, _ | ⟨m_φ, ms'⟩⟩
        · simp at hcond
        · simp at hcond
        · have hlen_ms' : idx.1.2.2.2.length = ms'.length := by simp at hcond; omega
          have ⟨hidxL, hidxP⟩ := (hIdx_mem _ _ _ _).mp hidx
          have ⟨hz1, hz2⟩ := hzip_sum1 idx.1.2.2.2 ms' hlen_ms'
          have hsum_bwd : (exponent idx.1.1, 0) + (idx.1.2.1, m_v) + (idx.1.2.2.1, m_φ) +
              (idx.1.2.2.2.zip ms').sum = (l, m') := by
            refine Prod.ext ?_ ?_
            · show exponent idx.1.1 + idx.1.2.1 + idx.1.2.2.1 + (idx.1.2.2.2.zip ms').sum.1 = l
              rw [hz1]; exact hLset_sum idx.1 hidxL
            · show 0 + m_v + m_φ + (idx.1.2.2.2.zip ms').sum.2 = m'
              rw [hz2, zero_add, add_assoc]
              simpa [List.sum_cons] using hcond.2
          have hlen_bwd : (idx.2.1.toMultiset.sort (· ≤ ·)).length = (idx.1.2.2.2.zip ms').length := by
            rw [List.length_zip, hlen_ms', min_self, ← hlen_ms', hidxP]
          have hval := hval_match idx.1.1 (idx.1.2.1, m_v) (idx.1.2.2.1, m_φ)
            (idx.1.2.2.2.zip ms') idx.2.1 idx.2.2.1 idx.2.2.2 hsum_bwd hlen_bwd
          rw [hzip_fst _ _ hlen_ms', hzip_snd _ _ hlen_ms'] at hval
          rw [show pack (idx, m_v :: m_φ :: ms') = Gidx idx (m_v :: m_φ :: ms') from ite_eq_left hidx]
          exact hval.symm
    -- Now compare LHS and RHS at each loop mode `k` and basis coordinate `o`.
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
    apply b.repr.injective
    ext o
    have hcoeff_res : ∀ (f : (J →₀ ℕ) → Polynomial HC),
        b.repr ((finiteSliceRestrictionCoefficient p c f n).coeff k) o =
          finiteSliceRestrictionCoefficient p c (fun m => b.repr ((f m).coeff k) o) n := by
      intro f
      rw [finiteSliceRestrictionCoefficient_def, finiteSliceRestrictionCoefficient_def,
        Polynomial.finsetSum_coeff, map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [AddMonoidAlgebra.coeff_smul_apply, map_smul, Finsupp.smul_apply]
    change b.repr ((∑ α ∈ (c a).support, c a α • finiteSliceRestrictionCoefficient p c
        (fun m => if ∀ j, Odd (theta j) → m j ≤ 1 then
          bulkStarTauV Y theta exponent character b deg B cor τ v α l m else 0) n).coeff k) o =
      b.repr ((bulkStarTauV Y degK exponent character b deg B cor τK vK a l n).coeff k) o
    rw [Polynomial.finsetSum_coeff, map_sum, Finsupp.finsetSum_apply]
    simp_rw [AddMonoidAlgebra.coeff_smul_apply, map_smul, Finsupp.smul_apply, hcoeff_res]
    -- Expand RHS using `hstar_expand` on `K`.
    rw [hstar_expand degK τK hτKpar vK a n hn hK_in_Lset k o]
    -- On LHS, rewrite each `α ∈ (c a).support` using `hstar_expand` on `J`.
    have hLHS_alpha : ∀ α ∈ (c a).support,
        finiteSliceRestrictionCoefficient p c
          (fun m => b.repr (((if ∀ j, Odd (theta j) → m j ≤ 1 then
            bulkStarTauV Y theta exponent character b deg B cor τ v α l m else 0)).coeff k) o) n =
        ∑ idx ∈ IdxFin,
          character idx.1.1 * Qc idx.2.2.1 idx.2.2.2 idx.1.1 idx.2.1 o *
            finiteSliceRestrictionCoefficient p c
              (koszulListConv theta
                ((fun u => ((bulkDerivSign theta α u : ℤ) : ℂ) * b.repr ((v idx.1.2.1 u).coeff k) idx.2.2.2) ::
                 (fun u => ((fourierLeftBulkCoefficient theta α u : ℤ) : ℂ) *
                    b.repr (τ idx.1.2.2.1 (u + Finsupp.single α 1)) idx.2.2.1) ::
                 ((idx.1.2.2.2.zip (idx.2.1.toMultiset.sort (· ≤ ·))).map
                    fun r => fun u => b.repr (τ r.1 u) r.2))) n := by
      intro α hα
      have hres_sum : ∀ (g : (LatTuple × (Fin N →₀ ℕ) × Fin N × Fin N) → (J →₀ ℕ) → ℂ),
          finiteSliceRestrictionCoefficient p c (fun m => ∑ idx ∈ IdxFin, g idx m) n =
            ∑ idx ∈ IdxFin, finiteSliceRestrictionCoefficient p c (g idx) n := by
        intro g
        rw [finiteSliceRestrictionCoefficient_def]
        simp_rw [Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun idx _ => (finiteSliceRestrictionCoefficient_def _ _ _ _).symm
      have hres_mul : ∀ (z : ℂ) (g : (J →₀ ℕ) → ℂ),
          finiteSliceRestrictionCoefficient p c (fun m => z * g m) n =
            z * finiteSliceRestrictionCoefficient p c g n := by
        intro z g
        rw [finiteSliceRestrictionCoefficient_def, finiteSliceRestrictionCoefficient_def,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by rw [smul_eq_mul, smul_eq_mul]; ring
      simp_rw [← hres_mul]
      rw [← hres_sum]
      rw [finiteSliceRestrictionCoefficient_def, finiteSliceRestrictionCoefficient_def]
      refine Finset.sum_congr rfl fun m hm => ?_
      congr 1
      by_cases hmq : ∀ j, Odd (theta j) → m j ≤ 1
      · rw [ite_eq_left hmq]
        have hcovJ : ∀ (dd : C) (ψ φ : L × (J →₀ ℕ)) (Λ : List (L × (J →₀ ℕ))),
            (exponent dd, 0) + ψ + φ + Λ.sum = (l, m) →
            v ψ.1 ψ.2 ≠ 0 →
            ((fourierLeftBulkCoefficient theta α φ.2 : ℤ) : ℂ) •
              τ φ.1 (φ.2 + Finsupp.single α 1) ≠ 0 →
            (∀ y ∈ Λ, τ y.1 y.2 ≠ 0) →
            (dd, ψ.1, φ.1, Λ.map Prod.fst) ∈ Lset := by
          intro dd ψ φ Λ hsum hvne hφne hΛne
          refine Finset.mem_biUnion.mpr ⟨(α, m), Finset.mem_product.mpr ⟨hα, hm⟩, ?_⟩
          rw [Set.Finite.mem_toFinset]
          exact ⟨(dd, ψ, φ, Λ), ⟨hsum, hvne, right_ne_zero_of_smul hφne, hΛne⟩, rfl⟩
        rw [hstar_expand theta τ hτpar v α m hmq hcovJ k o]
      · rw [ite_eq_right hmq, Polynomial.coeff_zero, map_zero, Finsupp.zero_apply]
        symm
        refine Finset.sum_eq_zero fun idx _ => ?_
        dsimp only [koszulListConv]
        rw [ite_eq_right hmq, mul_zero]
    have hsum_lhs : (∑ α ∈ (c a).support, c a α •
          finiteSliceRestrictionCoefficient p c
            (fun m => b.repr (((if ∀ j, Odd (theta j) → m j ≤ 1 then
              bulkStarTauV Y theta exponent character b deg B cor τ v α l m else 0)).coeff k) o) n) =
        ∑ α ∈ (c a).support, ∑ idx ∈ IdxFin,
          c a α * (character idx.1.1 * Qc idx.2.2.1 idx.2.2.2 idx.1.1 idx.2.1 o *
            finiteSliceRestrictionCoefficient p c
              (koszulListConv theta
                ((fun u => ((bulkDerivSign theta α u : ℤ) : ℂ) * b.repr ((v idx.1.2.1 u).coeff k) idx.2.2.2) ::
                 (fun u => ((fourierLeftBulkCoefficient theta α u : ℤ) : ℂ) *
                    b.repr (τ idx.1.2.2.1 (u + Finsupp.single α 1)) idx.2.2.1) ::
                 ((idx.1.2.2.2.zip (idx.2.1.toMultiset.sort (· ≤ ·))).map
                    fun r => fun u => b.repr (τ r.1 u) r.2))) n) := by
      refine Finset.sum_congr rfl fun α hα => ?_
      rw [hLHS_alpha α hα, smul_eq_mul, Finset.mul_sum]
    rw [hsum_lhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun idx _ => ?_
    have hpull : (∑ α ∈ (c a).support, c a α * (character idx.1.1 * Qc idx.2.2.1 idx.2.2.2 idx.1.1 idx.2.1 o *
          finiteSliceRestrictionCoefficient p c
            (koszulListConv theta
              ((fun u => ((bulkDerivSign theta α u : ℤ) : ℂ) * b.repr ((v idx.1.2.1 u).coeff k) idx.2.2.2) ::
               (fun u => ((fourierLeftBulkCoefficient theta α u : ℤ) : ℂ) *
                  b.repr (τ idx.1.2.2.1 (u + Finsupp.single α 1)) idx.2.2.1) ::
               ((idx.1.2.2.2.zip (idx.2.1.toMultiset.sort (· ≤ ·))).map
                  fun r => fun u => b.repr (τ r.1 u) r.2))) n)) =
        character idx.1.1 * Qc idx.2.2.1 idx.2.2.2 idx.1.1 idx.2.1 o *
          ∑ α ∈ (c a).support, c a α *
            finiteSliceRestrictionCoefficient p c
              (koszulListConv theta
                ((fun u => ((bulkDerivSign theta α u : ℤ) : ℂ) * b.repr ((v idx.1.2.1 u).coeff k) idx.2.2.2) ::
                 (fun u => ((fourierLeftBulkCoefficient theta α u : ℤ) : ℂ) *
                    b.repr (τ idx.1.2.2.1 (u + Finsupp.single α 1)) idx.2.2.1) ::
                 ((idx.1.2.2.2.zip (idx.2.1.toMultiset.sort (· ≤ ·))).map
                    fun r => fun u => b.repr (τ r.1 u) r.2))) n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => by ring
    rw [hpull]
    congr 1
    -- Apply `finiteSliceRestrictionCoefficient_koszulListConv` to each `α ∈ (c a).support`!
    have hα_term : ∀ α ∈ (c a).support,
        finiteSliceRestrictionCoefficient p c
          (koszulListConv theta
            ((fun u => ((bulkDerivSign theta α u : ℤ) : ℂ) * b.repr ((v idx.1.2.1 u).coeff k) idx.2.2.2) ::
             (fun u => ((fourierLeftBulkCoefficient theta α u : ℤ) : ℂ) *
                b.repr (τ idx.1.2.2.1 (u + Finsupp.single α 1)) idx.2.2.1) ::
             ((idx.1.2.2.2.zip (idx.2.1.toMultiset.sort (· ≤ ·))).map
                fun r => fun u => b.repr (τ r.1 u) r.2))) n =
        koszulListConv degK
          ((fun u => ((bulkDerivSign degK a u : ℤ) : ℂ) * b.repr ((vK idx.1.2.1 u).coeff k) idx.2.2.2) ::
           (finiteSliceRestrictionCoefficient p c
             (fun u => ((fourierLeftBulkCoefficient theta α u : ℤ) : ℂ) *
               b.repr (τ idx.1.2.2.1 (u + Finsupp.single α 1)) idx.2.2.1)) ::
           ((idx.1.2.2.2.zip (idx.2.1.toMultiset.sort (· ≤ ·))).map
             fun r => fun u => b.repr (τK r.1 u) r.2)) n := by
      intro α hα
      rw [finiteSliceRestrictionCoefficient_koszulListConv p degK theta hp c hc]
      rw [List.map_cons, List.map_cons, List.map_map]
      have hα_odd : Odd (theta α) ↔ Odd (degK a) :=
        (hc a α (Finsupp.mem_support_iff.mp hα)).trans (hp a).symm
      have hf0 : finiteSliceRestrictionCoefficient p c
            (fun u => ((bulkDerivSign theta α u : ℤ) : ℂ) * b.repr ((v idx.1.2.1 u).coeff k) idx.2.2.2) =
          fun u => ((bulkDerivSign degK a u : ℤ) : ℂ) * b.repr ((vK idx.1.2.1 u).coeff k) idx.2.2.2 := by
        funext u
        have hbd := finiteSliceRestrictionCoefficient_bulkDerivSign p degK theta hp c hc
          (fun m => b.repr ((v idx.1.2.1 m).coeff k) idx.2.2.2) a α hα_odd u
        simp only [smul_eq_mul] at hbd
        rw [hbd]
        congr 1
        dsimp only [vK]
        rw [finiteSliceRestrictionCoefficient_def, finiteSliceRestrictionCoefficient_def,
          Polynomial.finsetSum_coeff, map_sum, Finsupp.finsetSum_apply]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [AddMonoidAlgebra.coeff_smul_apply, map_smul, Finsupp.smul_apply]
      have hfs : List.map (finiteSliceRestrictionCoefficient p c ∘
            fun r : L × Fin N => fun u => b.repr (τ r.1 u) r.2)
            (idx.1.2.2.2.zip (idx.2.1.toMultiset.sort (· ≤ ·))) =
          List.map (fun r : L × Fin N => fun u => b.repr (τK r.1 u) r.2)
            (idx.1.2.2.2.zip (idx.2.1.toMultiset.sort (· ≤ ·))) := by
        refine List.map_congr_left fun r _ => ?_
        funext u
        dsimp only [Function.comp_def, τK]
        rw [finiteSliceRestrictionCoefficient_def, finiteSliceRestrictionCoefficient_def,
          map_sum, Finsupp.finsetSum_apply]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [map_smul, Finsupp.smul_apply]
      rw [hf0, hfs]
    have hsum_mid : (∑ α ∈ (c a).support, c a α *
          finiteSliceRestrictionCoefficient p c
            (koszulListConv theta
              ((fun u => ((bulkDerivSign theta α u : ℤ) : ℂ) * b.repr ((v idx.1.2.1 u).coeff k) idx.2.2.2) ::
               (fun u => ((fourierLeftBulkCoefficient theta α u : ℤ) : ℂ) *
                  b.repr (τ idx.1.2.2.1 (u + Finsupp.single α 1)) idx.2.2.1) ::
               ((idx.1.2.2.2.zip (idx.2.1.toMultiset.sort (· ≤ ·))).map
                  fun r => fun u => b.repr (τ r.1 u) r.2))) n) =
        ∑ α ∈ (c a).support, c a α *
          koszulListConv degK
            ((fun u => ((bulkDerivSign degK a u : ℤ) : ℂ) * b.repr ((vK idx.1.2.1 u).coeff k) idx.2.2.2) ::
             (finiteSliceRestrictionCoefficient p c
               (fun u => ((fourierLeftBulkCoefficient theta α u : ℤ) : ℂ) *
                 b.repr (τ idx.1.2.2.1 (u + Finsupp.single α 1)) idx.2.2.1)) ::
             ((idx.1.2.2.2.zip (idx.2.1.toMultiset.sort (· ≤ ·))).map
               fun r => fun u => b.repr (τK r.1 u) r.2)) n :=
      Finset.sum_congr rfl fun α hα => congrArg (c a α * ·) (hα_term α hα)
    rw [hsum_mid]
    -- Linearity of `koszulListConv` in the second slot!
    have hlin2 : ∀ (g0 : (K →₀ ℕ) → ℂ) (g1 : J → (K →₀ ℕ) → ℂ) (gs : List ((K →₀ ℕ) → ℂ)),
        (∑ α ∈ (c a).support, c a α * koszulListConv degK (g0 :: g1 α :: gs) n) =
          koszulListConv degK (g0 :: (fun u => ∑ α ∈ (c a).support, c a α * g1 α u) :: gs) n := by
      intro g0 g1 gs
      dsimp only [koszulListConv]
      simp_rw [ite_eq_left hn, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv2_hn : ∀ i, Odd (degK i) → v.2 i ≤ 1 := by
        intro i hi
        have hle : v.2 i ≤ n i := by
          have := congrArg (fun f : K →₀ ℕ => f i) (Finset.mem_antidiagonal.mp hv)
          rw [Finsupp.add_apply] at this; omega
        exact le_trans hle (hn i hi)
      simp_rw [ite_eq_left hv2_hn, zsmul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => by ring
    rw [hlin2]
    congr 2
    congr 1
    funext u
    have hld := finiteSliceRestrictionCoefficient_leftDeriv p degK theta hp c hc
      (fun m => b.repr (τ idx.1.2.2.1 m) idx.2.2.1) a u
    simp only [smul_eq_mul] at hld
    rw [← hld]
    congr 1
    dsimp only [τK]
    rw [finiteSliceRestrictionCoefficient_def, finiteSliceRestrictionCoefficient_def,
      map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, Finsupp.smul_apply]

/-- Finite-slice restriction preserves `FourierChamberScalarAction` whenever the lattice
decomposition pairs for each pair of ambient monomials are finite. -/
theorem finiteSliceRestrictionCoefficient_chamberScalarAction
    {L K J H : Type} [AddCommMonoid L] [Fintype K] [LinearOrder K] [LinearOrder J]
    [Ring H] [Algebra ℂ H]
    (p : K → ZMod 2) (degK : K → ℤ) (theta : J → ℤ)
    (hp : ∀ i, Odd (degK i) ↔ p i = 1)
    (c : K → J →₀ ℂ) (hc : ∀ i j, c i j ≠ 0 → (Odd (theta j) ↔ p i = 1))
    (s : L → (J →₀ ℕ) → Polynomial ℂ)
    (v out : L → (J →₀ ℕ) → Polynomial H)
    (hact : FourierChamberScalarAction theta s v out)
    (hlat : ∀ (l : L) (m₁ m₂ : J →₀ ℕ),
      {q : L × L | q.1 + q.2 = l ∧ s q.1 m₁ ≠ 0 ∧ v q.2 m₂ ≠ 0}.Finite) :
    FourierChamberScalarAction degK
      (fun l n => finiteSliceRestrictionCoefficient p c (s l) n)
      (fun l n => finiteSliceRestrictionCoefficient p c (v l) n)
      (fun l n => finiteSliceRestrictionCoefficient p c (out l) n) := by
  let Lf (j : J) : SuperMvPowerSeries p (AlgHom.id ℂ ℂ) :=
    ∑ i, (c i j) • SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) i
  let W (m : J →₀ ℕ) : SuperMvPowerSeries p (AlgHom.id ℂ ℂ) :=
    ((m.support.sort (· ≤ ·)).map fun j => Lf j ^ m j).prod
  let supp : Finset J := Finset.univ.biUnion fun i => (c i).support
  have hW_mem_supp : ∀ (m : J →₀ ℕ) (u : K →₀ ℕ), (W m).coeff u ≠ 0 →
      m.support ⊆ supp ∧ Finsupp.degree m = Finsupp.degree u := by
    intro m u hne
    have hx : ∀ j (v' : K →₀ ℕ), (Lf j).coeff v' ≠ 0 →
        v'.sum (fun _ e => (e : ℤ) * 1) = 1 := by
      intro j v' hv'
      dsimp only [Lf] at hv'
      rw [superCoeff_sum] at hv'
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv'
      rw [SuperMvPowerSeries.coeff_smul] at hi
      have hv_eq : v' = Finsupp.single i 1 := by
        by_contra hne'
        exact right_ne_zero_of_smul hi (SuperMvPowerSeries.coeff_X_ne hne')
      rw [hv_eq, Finsupp.sum_single_index (by simp)]; simp
    have hdeg : Finsupp.degree m = Finsupp.degree u := by
      have hw := superLinearForms_prod_weight (fun _ : J => (1 : ℤ)) (fun _ : K => (1 : ℤ))
        Lf hx m (m.support.sort (· ≤ ·)) u hne
      have hL : (u.sum fun _ e => (e : ℤ) * 1) = ((Finsupp.degree u : ℕ) : ℤ) := by
        rw [Finsupp.degree_apply]; simp [Finsupp.sum]
      have hR : ((m.support.sort (· ≤ ·)).map fun j => (m j : ℤ) * 1).sum =
          ((Finsupp.degree m : ℕ) : ℤ) := by
        simp only [mul_one]
        rw [← List.sum_toFinset (fun j => (m j : ℤ)) (Finset.sort_nodup _ _),
          Finset.sort_toFinset, Finsupp.degree_apply]
        simp
      rw [hL, hR] at hw
      exact_mod_cast hw.symm
    have hsupp : m.support ⊆ supp := by
      intro j hj
      by_contra hnot
      have hLj : Lf j = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hci : c i j = 0 := by
          by_contra hne0
          exact hnot (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
            Finsupp.mem_support_iff.mpr hne0⟩)
        rw [hci, zero_smul]
      have hpow : Lf j ^ m j = 0 := by
        rw [hLj, zero_pow (Finsupp.mem_support_iff.mp hj)]
      have hW0 : W m = 0 := List.prod_eq_zero (List.mem_map.mpr ⟨j,
        (Finset.mem_sort (· ≤ ·)).mpr hj, hpow⟩)
      exact hne (by rw [hW0, SuperMvPowerSeries.coeff_zero])
    exact ⟨hsupp, hdeg⟩
  -- Bilinear map `Polynomial ℂ →ₗ[ℂ] Polynomial H →ₗ[ℂ] Polynomial H`
  let Bmul : Polynomial ℂ →ₗ[ℂ] Polynomial H →ₗ[ℂ] Polynomial H :=
    { toFun := fun q =>
        { toFun := fun w => q.map (algebraMap ℂ H) * w
          map_add' := fun w₁ w₂ => mul_add _ _ _
          map_smul' := fun z w => by
            rw [RingHom.id_apply]
            refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
            change (q.map (algebraMap ℂ H) * z • w).coeff k = (z • (q.map (algebraMap ℂ H) * w)).coeff k
            rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_mul, Polynomial.coeff_mul, Finset.smul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [AddMonoidAlgebra.coeff_smul_apply, Algebra.mul_smul_comm] }
      map_add' := fun q₁ q₂ => LinearMap.ext fun w => by
        show (q₁ + q₂).map (algebraMap ℂ H) * w = q₁.map (algebraMap ℂ H) * w + q₂.map (algebraMap ℂ H) * w
        rw [Polynomial.map_add, add_mul]
      map_smul' := fun z q => LinearMap.ext fun w => by
        show (z • q).map (algebraMap ℂ H) * w = z • (q.map (algebraMap ℂ H) * w)
        refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
        rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_mul, Polynomial.coeff_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Polynomial.coeff_map, Polynomial.coeff_map, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
          map_mul, mul_assoc, ← Algebra.smul_def] }
  refine fourierChamberScalarAction_of_spec degK _ _ _ fun l n => ?_
  let allLe : Finset (J →₀ ℕ) :=
    (supp.finsupp fun _ => Finset.range (Finsupp.degree n + 1)).filter
      (fun m => Finsupp.degree m ≤ Finsupp.degree n)
  have hmem_allLe : ∀ (m : J →₀ ℕ), m.support ⊆ supp → Finsupp.degree m ≤ Finsupp.degree n →
      m ∈ allLe := by
    intro m hsupp hdeg
    rw [Finset.mem_filter, Finset.mem_finsupp_iff]
    refine ⟨⟨hsupp, fun j _ => ?_⟩, hdeg⟩
    rw [Finset.mem_range]
    have hle : m j ≤ Finsupp.degree m := by
      rw [Finsupp.degree_apply]
      by_cases hj : j ∈ m.support
      · exact Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) hj
      · rw [Finsupp.notMem_support_iff.mp hj]; exact Nat.zero_le _
    omega
  let LPairs : Finset (L × L) :=
    (allLe ×ˢ allLe).biUnion fun mm => (hlat l mm.1 mm.2).toFinset
  have hLP_sum : ∀ q ∈ LPairs, q.1 + q.2 = l := by
    intro q hq
    obtain ⟨mm, -, hq'⟩ := Finset.mem_biUnion.mp hq
    exact ((Set.Finite.mem_toFinset _).mp hq').1
  let termK : ((L × (K →₀ ℕ)) × (L × (K →₀ ℕ))) → Polynomial H := fun t =>
    if t.1.1 + t.2.1 = l ∧ t.1.2 + t.2.2 = n ∧ (∀ j, Odd (degK j) → n j ≤ 1) then
      bulkKoszulSign degK (t.1.2.toMultiset.sort ++ t.2.2.toMultiset.sort).get •
        ((finiteSliceRestrictionCoefficient p c (s t.1.1) t.1.2).map (algebraMap ℂ H) *
          finiteSliceRestrictionCoefficient p c (v t.2.1) t.2.2)
    else 0
  let emb : (L × L) × ((K →₀ ℕ) × (K →₀ ℕ)) → (L × (K →₀ ℕ)) × (L × (K →₀ ℕ)) :=
    fun r => ((r.1.1, r.2.1), (r.1.2, r.2.2))
  have hemb_inj : Function.Injective emb := by
    rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ ⟨⟨a1', a2'⟩, ⟨b1', b2'⟩⟩ h
    simp only [emb, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := h; rfl
  let Sset : Finset ((L × (K →₀ ℕ)) × (L × (K →₀ ℕ))) :=
    (LPairs ×ˢ Finset.antidiagonal n).map ⟨emb, hemb_inj⟩
  have hsuppK : Function.support termK ⊆ Sset := by
    rintro ⟨⟨l₁, n₁⟩, ⟨l₂, n₂⟩⟩ ht
    rw [Function.mem_support] at ht
    dsimp only [termK] at ht
    have hc : l₁ + l₂ = l ∧ n₁ + n₂ = n ∧ ∀ i, Odd (degK i) → n i ≤ 1 := by
      by_contra hc; exact ht (ite_eq_right hc)
    rw [ite_eq_left hc] at ht
    have hmul_ne := right_ne_zero_of_smul ht
    have hs_ne : finiteSliceRestrictionCoefficient p c (s l₁) n₁ ≠ 0 := fun h0 =>
      hmul_ne (by rw [h0, Polynomial.map_zero, zero_mul])
    have hv_ne : finiteSliceRestrictionCoefficient p c (v l₂) n₂ ≠ 0 := fun h0 =>
      hmul_ne (by rw [h0, mul_zero])
    rw [finiteSliceRestrictionCoefficient_def] at hs_ne hv_ne
    obtain ⟨m₁, -, hm₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs_ne
    obtain ⟨m₂, -, hm₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv_ne
    have ⟨hs1, hd1⟩ := hW_mem_supp m₁ n₁ (left_ne_zero_of_smul hm₁)
    have ⟨hs2, hd2⟩ := hW_mem_supp m₂ n₂ (left_ne_zero_of_smul hm₂)
    have hdeg_le1 : Finsupp.degree m₁ ≤ Finsupp.degree n := by
      rw [hd1, ← hc.2.1, map_add]; exact Nat.le_add_right _ _
    have hdeg_le2 : Finsupp.degree m₂ ≤ Finsupp.degree n := by
      rw [hd2, ← hc.2.1, map_add]; exact Nat.le_add_left _ _
    have hlp : (l₁, l₂) ∈ LPairs :=
      Finset.mem_biUnion.mpr ⟨(m₁, m₂),
        Finset.mem_product.mpr ⟨hmem_allLe m₁ hs1 hdeg_le1, hmem_allLe m₂ hs2 hdeg_le2⟩,
        (Set.Finite.mem_toFinset _).mpr ⟨hc.1, right_ne_zero_of_smul hm₁, right_ne_zero_of_smul hm₂⟩⟩
    exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨((l₁, l₂), (n₁, n₂)),
      Finset.mem_product.mpr ⟨hlp, Finset.mem_antidiagonal.mpr hc.2.1⟩, rfl⟩)
  refine ⟨?_, ?_⟩
  · convert (Finset.finite_toSet Sset).subset hsuppK
  · have hsum_goal : finiteSliceRestrictionCoefficient p c (out l) n = ∑ᶠ t, termK t := by
      rw [finsum_eq_sum_of_support_subset termK hsuppK, Finset.sum_map, Finset.sum_product]
      -- Rewrite LHS `finiteSliceRestrictionCoefficient p c (out l) n` via `LPairs` and `koszulConv`.
      have hout_eq : ∀ m ∈ ((supp.finsupp fun _ => Finset.range (Finsupp.degree n + 1)).filter
          (fun m => Finsupp.degree m = Finsupp.degree n)),
          out l m = ∑ q ∈ LPairs,
            if ∀ j, Odd (theta j) → m j ≤ 1 then
              ∑ u ∈ Finset.antidiagonal m,
                bulkKoszulSign theta (u.1.toMultiset.sort (· ≤ ·) ++ u.2.toMultiset.sort (· ≤ ·)).get •
                  Bmul (s q.1 u.1) (v q.2 u.2)
            else 0 := by
        intro m hm
        have ⟨hm_supp, hm_deg⟩ : m.support ⊆ supp ∧ Finsupp.degree m = Finsupp.degree n := by
          rw [Finset.mem_filter, Finset.mem_finsupp_iff] at hm
          exact ⟨hm.1.1, hm.2⟩
        have hspec := (fourierChamberScalarAction_spec theta s v out hact l m).2
        rw [hspec]
        let embJ : (L × L) × ((J →₀ ℕ) × (J →₀ ℕ)) → (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) :=
          fun r => ((r.1.1, r.2.1), (r.1.2, r.2.2))
        have hembJ_inj : Function.Injective embJ := by
          rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ ⟨⟨a1', a2'⟩, ⟨b1', b2'⟩⟩ h
          simp only [embJ, Prod.mk.injEq] at h
          obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := h; rfl
        have hsuppJ : Function.support (fun t : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) =>
            if t.1.1 + t.2.1 = l ∧ t.1.2 + t.2.2 = m ∧ (∀ j, Odd (theta j) → m j ≤ 1) then
              bulkKoszulSign theta (t.1.2.toMultiset.sort ++ t.2.2.toMultiset.sort).get •
                ((s t.1.1 t.1.2).map (algebraMap ℂ H) * v t.2.1 t.2.2)
            else 0) ⊆ ((LPairs ×ˢ Finset.antidiagonal m).map ⟨embJ, hembJ_inj⟩) := by
          rintro ⟨⟨l₁, m₁⟩, ⟨l₂, m₂⟩⟩ ht
          rw [Function.mem_support] at ht
          have hc : l₁ + l₂ = l ∧ m₁ + m₂ = m ∧ ∀ j, Odd (theta j) → m j ≤ 1 := by
            by_contra hc; exact ht (ite_eq_right hc)
          rw [ite_eq_left hc] at ht
          have hmul_ne := right_ne_zero_of_smul ht
          have hs_ne : s l₁ m₁ ≠ 0 := fun h0 => hmul_ne (by rw [h0, Polynomial.map_zero, zero_mul])
          have hv_ne : v l₂ m₂ ≠ 0 := fun h0 => hmul_ne (by rw [h0, mul_zero])
          have hs1 : m₁.support ⊆ supp := fun j hj => hm_supp (by
            rw [Finsupp.mem_support_iff] at hj ⊢
            rw [← hc.2.1, Finsupp.add_apply]; omega)
          have hs2 : m₂.support ⊆ supp := fun j hj => hm_supp (by
            rw [Finsupp.mem_support_iff] at hj ⊢
            rw [← hc.2.1, Finsupp.add_apply]; omega)
          have hd1 : Finsupp.degree m₁ ≤ Finsupp.degree n := by
            rw [← hm_deg, ← hc.2.1, map_add]; exact Nat.le_add_right _ _
          have hd2 : Finsupp.degree m₂ ≤ Finsupp.degree n := by
            rw [← hm_deg, ← hc.2.1, map_add]; exact Nat.le_add_left _ _
          have hlp : (l₁, l₂) ∈ LPairs :=
            Finset.mem_biUnion.mpr ⟨(m₁, m₂),
              Finset.mem_product.mpr ⟨hmem_allLe m₁ hs1 hd1, hmem_allLe m₂ hs2 hd2⟩,
              (Set.Finite.mem_toFinset _).mpr ⟨hc.1, hs_ne, hv_ne⟩⟩
          exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨((l₁, l₂), (m₁, m₂)),
            Finset.mem_product.mpr ⟨hlp, Finset.mem_antidiagonal.mpr hc.2.1⟩, rfl⟩)
        rw [finsum_eq_sum_of_support_subset _ hsuppJ, Finset.sum_map, Finset.sum_product]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hq_sum := hLP_sum q hq
        by_cases hmq : ∀ j, Odd (theta j) → m j ≤ 1
        · rw [ite_eq_left hmq]
          refine Finset.sum_congr rfl fun u hu => ?_
          dsimp only [Function.Embedding.coeFn_mk, embJ, Bmul]
          rw [ite_eq_left ⟨hq_sum, Finset.mem_antidiagonal.mp hu, hmq⟩]
          convert rfl
        · rw [ite_eq_right hmq]
          refine Finset.sum_eq_zero fun u _ => ?_
          dsimp only [Function.Embedding.coeFn_mk, embJ]
          exact ite_eq_right fun hc => hmq hc.2.2
      rw [finiteSliceRestrictionCoefficient_def]
      have hswap : (∑ m ∈ ((supp.finsupp fun _ => Finset.range (Finsupp.degree n + 1)).filter
            (fun m => Finsupp.degree m = Finsupp.degree n)),
            (W m).coeff n • out l m) =
          ∑ q ∈ LPairs,
            finiteSliceRestrictionCoefficient p c
              (fun m => if ∀ j, Odd (theta j) → m j ≤ 1 then
                ∑ u ∈ Finset.antidiagonal m,
                  bulkKoszulSign theta (u.1.toMultiset.sort (· ≤ ·) ++ u.2.toMultiset.sort (· ≤ ·)).get •
                    Bmul (s q.1 u.1) (v q.2 u.2)
                else 0) n := by
        calc (∑ m ∈ ((supp.finsupp fun _ => Finset.range (Finsupp.degree n + 1)).filter
                (fun m => Finsupp.degree m = Finsupp.degree n)), (W m).coeff n • out l m)
            = ∑ m ∈ ((supp.finsupp fun _ => Finset.range (Finsupp.degree n + 1)).filter
                (fun m => Finsupp.degree m = Finsupp.degree n)),
                ∑ q ∈ LPairs, (W m).coeff n •
                  (if ∀ j, Odd (theta j) → m j ≤ 1 then
                    ∑ u ∈ Finset.antidiagonal m,
                      bulkKoszulSign theta (u.1.toMultiset.sort (· ≤ ·) ++ u.2.toMultiset.sort (· ≤ ·)).get •
                        Bmul (s q.1 u.1) (v q.2 u.2)
                    else 0) :=
              Finset.sum_congr rfl fun m hm => by rw [hout_eq m hm, Finset.smul_sum]
          _ = ∑ q ∈ LPairs, ∑ m ∈ ((supp.finsupp fun _ => Finset.range (Finsupp.degree n + 1)).filter
                (fun m => Finsupp.degree m = Finsupp.degree n)),
                (W m).coeff n •
                  (if ∀ j, Odd (theta j) → m j ≤ 1 then
                    ∑ u ∈ Finset.antidiagonal m,
                      bulkKoszulSign theta (u.1.toMultiset.sort (· ≤ ·) ++ u.2.toMultiset.sort (· ≤ ·)).get •
                        Bmul (s q.1 u.1) (v q.2 u.2)
                    else 0) := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun q _ => (finiteSliceRestrictionCoefficient_def _ _ _ _).symm
      show (∑ m ∈ ((supp.finsupp fun _ => Finset.range (Finsupp.degree n + 1)).filter
            (fun m => Finsupp.degree m = Finsupp.degree n)), (W m).coeff n • out l m) = _
      rw [hswap]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [finiteSliceRestrictionCoefficient_koszulConv p degK theta hp c hc Bmul (s q.1) (v q.2) n]
      have hq_sum := hLP_sum q hq
      by_cases hn : ∀ i, Odd (degK i) → n i ≤ 1
      · rw [ite_eq_left hn]
        refine Finset.sum_congr rfl fun u hu => ?_
        dsimp only [Function.Embedding.coeFn_mk, emb, termK, Bmul]
        rw [ite_eq_left ⟨hq_sum, Finset.mem_antidiagonal.mp hu, hn⟩]
        convert rfl
      · rw [ite_eq_right hn]
        symm
        refine Finset.sum_eq_zero fun u _ => ?_
        dsimp only [Function.Embedding.coeFn_mk, emb, termK]
        exact ite_eq_right fun hc => hn hc.2.2
    convert hsum_goal

end HodgeAtoms
