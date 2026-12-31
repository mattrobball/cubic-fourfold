module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.action.coefficient.basic
import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.action.coefficient.basic.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra_public.monomialBidegree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion.api
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.recognition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion.api.functoriality_public.limitProj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion.api.functoriality_public.limitProj.api

public noncomputable section

open scoped BigOperators TensorProduct

namespace HodgeAtoms

open Classical

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])

variable (R : Type) [CommRing R] {H : Type} [AddCommGroup H] [Module R H]
  (GH : TauCeti.InternalGrading R H ℤ) {M : Type} [AddCommMonoid M]
  [Finset.HasAntidiagonal M]
  (degM : M →+ ℤ) (wt : M →+ ℝ)
  (d : {a : ℕ // 0 < a} → ℕ)

/-- The size of a bulk monomial: total even exponent plus odd support card. -/
def gradedNovikovBulkMonomialSize (μ : BulkIndex[d]) : ℕ :=
  (μ.1.sum fun _ n => n) + μ.2.card

/-- The second summand of a bulk decomposition has size at most the whole. -/
theorem gradedNovikovBulkMonomialSize_sdiff_le {p₁ p₂ μ₁ : EvenIdx[d] →₀ ℕ}
    {μ₂ t : Finset OddIdx[d]} (hp : p₁ + p₂ = μ₁) :
    gradedNovikovBulkMonomialSize d (p₂, μ₂ \ t) ≤
      gradedNovikovBulkMonomialSize d (μ₁, μ₂) := by
  have hsum_eq : (μ₁.sum fun _ n => n) =
      (p₁.sum fun _ n => n) + (p₂.sum fun _ n => n) := by
    rw [← hp]
    exact Finsupp.sum_add_index (fun a _ => by simp) (fun a _ b₁ b₂ => by simp)
  have hcard : (μ₂ \ t).card ≤ μ₂.card := Finset.card_le_card Finset.sdiff_subset
  simp only [gradedNovikovBulkMonomialSize]
  omega

/-- The second summand of a bulk decomposition with nonzero first summand has
strictly smaller size. -/
theorem gradedNovikovBulkMonomialSize_sdiff_lt {p₁ p₂ μ₁ : EvenIdx[d] →₀ ℕ}
    {μ₂ t : Finset OddIdx[d]} (hp : p₁ + p₂ = μ₁) (ht : t ⊆ μ₂)
    (hne : p₁ ≠ 0 ∨ t ≠ ∅) :
    gradedNovikovBulkMonomialSize d (p₂, μ₂ \ t) <
      gradedNovikovBulkMonomialSize d (μ₁, μ₂) := by
  have hsum_eq : (μ₁.sum fun _ n => n) =
      (p₁.sum fun _ n => n) + (p₂.sum fun _ n => n) := by
    rw [← hp]
    exact Finsupp.sum_add_index (fun a _ => by simp) (fun a _ b₁ b₂ => by simp)
  have hcard_le : (μ₂ \ t).card ≤ μ₂.card := Finset.card_le_card Finset.sdiff_subset
  have hlt : (p₂.sum fun _ n => n) < (μ₁.sum fun _ n => n) ∨
      (μ₂ \ t).card < μ₂.card := by
    rcases hne with hp₁ | htne
    · left
      have hpos : 0 < (p₁.sum fun _ n => n) := by
        obtain ⟨a, ha⟩ : ∃ a, p₁ a ≠ 0 := by
          by_contra hcon
          push_neg at hcon
          exact hp₁ (Finsupp.ext fun a => by simp [hcon a])
        have hle : p₁ a ≤ ∑ i ∈ p₁.support, p₁ i :=
          Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr ha)
        exact Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero ha) hle
      omega
    · right
      have hcard_eq : (μ₂ \ t).card = μ₂.card - t.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr ht]
      have hcardpos : 0 < t.card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr htne)
      have hcardle : t.card ≤ μ₂.card := Finset.card_le_card ht
      omega
  simp only [gradedNovikovBulkMonomialSize]
  omega

/-- If `e₁ ≠ 0` in a cancellative monoid with positive weights, the second
summand of a decomposition of `e₁ + e₂` has fewer antidiagonal decompositions. -/
theorem gradedNovikovBulk_antidiagonal_card_lt (hwt : ∀ q, 0 ≤ wt q)
    (hwtpos : ∀ q : M, q ≠ 0 → 0 < wt q)
    (hcan : ∀ a b c : M, a + c = b + c → a = b)
    {e₁ e₂ : M} (he₁ : e₁ ≠ 0) :
    (Finset.antidiagonal e₂).card < (Finset.antidiagonal (e₁ + e₂)).card := by
  classical
  let φ : M × M → M × M := fun x => (x.1, x.2 + e₁)
  have hφinj : Function.Injective φ := by
    intro x y hxy
    have hxy' : (x.1, x.2 + e₁) = (y.1, y.2 + e₁) := hxy
    have h12 := Prod.ext_iff.mp hxy'
    exact Prod.ext h12.1 (hcan x.2 y.2 e₁ h12.2)
  have himage : (Finset.antidiagonal e₂).image φ ⊆ Finset.antidiagonal (e₁ + e₂) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_antidiagonal] at hx ⊢
    calc x.1 + (x.2 + e₁) = (x.1 + x.2) + e₁ := by rw [add_assoc]
      _ = e₂ + e₁ := by rw [hx]
      _ = e₁ + e₂ := add_comm _ _
  have hq0 : (e₁ + e₂, 0) ∈ Finset.antidiagonal (e₁ + e₂) :=
    Finset.mem_antidiagonal.mpr (add_zero _)
  have hnot : (e₁ + e₂, (0 : M)) ∉ (Finset.antidiagonal e₂).image φ := by
    intro hmem
    obtain ⟨x, _, heq⟩ := Finset.mem_image.mp hmem
    have h20 : x.2 + e₁ = 0 := congrArg Prod.snd heq
    have hwt0 : wt x.2 + wt e₁ = 0 := by
      have hh := congrArg wt h20
      rwa [map_add, map_zero] at hh
    have hwte₁ : wt e₁ = 0 :=
      le_antisymm (by have hh := hwt x.2; linarith) (hwt e₁)
    exact absurd hwte₁ (ne_of_gt (hwtpos e₁ he₁))
  have hssub : (Finset.antidiagonal e₂).image φ ⊂ Finset.antidiagonal (e₁ + e₂) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨himage, fun hh => hnot (by rw [hh]; exact hq0)⟩
  have hcardimage : ((Finset.antidiagonal e₂).image φ).card =
      (Finset.antidiagonal e₂).card :=
    Finset.card_image_of_injective _ hφinj
  rw [← hcardimage]
  exact Finset.card_lt_card hssub

/-- The measure (antidiagonal count plus bulk size) strictly decreases along
every nonzero kernel part of a convolution decomposition. -/
theorem gradedNovikovBulkMeasure_lt (hwt : ∀ q, 0 ≤ wt q)
    (hwtpos : ∀ q : M, q ≠ 0 → 0 < wt q)
    (hcan : ∀ a b c : M, a + c = b + c → a = b)
    {e : M × M} {q : M} {p : (EvenIdx[d] →₀ ℕ) × (EvenIdx[d] →₀ ℕ)}
    {μ : BulkIndex[d]} {t : Finset OddIdx[d]}
    (he : e ∈ Finset.antidiagonal q) (hp : p ∈ Finset.antidiagonal μ.1)
    (ht : t ∈ μ.2.powerset) (hne : e.1 ≠ 0 ∨ p.1 ≠ 0 ∨ t ≠ ∅) :
    (Finset.antidiagonal e.2).card +
        gradedNovikovBulkMonomialSize d (p.2, μ.2 \ t) <
      (Finset.antidiagonal q).card + gradedNovikovBulkMonomialSize d μ := by
  have heq : e.1 + e.2 = q := Finset.mem_antidiagonal.mp he
  have hpq : p.1 + p.2 = μ.1 := Finset.mem_antidiagonal.mp hp
  have htsub : t ⊆ μ.2 := Finset.mem_powerset.mp ht
  by_cases he₁ : e.1 = 0
  · have he₂ : e.2 = q := by
      rw [he₁, zero_add] at heq
      exact heq
    have hne' : p.1 ≠ 0 ∨ t ≠ ∅ := by
      rcases hne with h | h | h
      · exact absurd he₁ h
      · exact Or.inl h
      · exact Or.inr h
    have hsize_lt := gradedNovikovBulkMonomialSize_sdiff_lt d hpq htsub hne'
    rw [Prod.eta] at hsize_lt
    rw [he₂]
    omega
  · have hcard : (Finset.antidiagonal e.2).card < (Finset.antidiagonal q).card := by
      have hh := gradedNovikovBulk_antidiagonal_card_lt wt hwt hwtpos hcan (e₂ := e.2) he₁
      rwa [heq] at hh
    have hsize_le := gradedNovikovBulkMonomialSize_sdiff_le d hpq (μ₂ := μ.2) (t := t)
    rw [Prod.eta] at hsize_le
    omega

/-- The odd monomial sign against the empty odd monomial is `1`. -/
theorem oddMonomialSign_empty_right (s : Finset OddIdx[d]) :
    oddMonomialSign d s ∅ = 1 := by
  rw [oddMonomialSign_def]
  have hind : Finsupp.indicator (∅ : Finset OddIdx[d]) (fun _ _ => (1 : ℕ)) = 0 := by
    ext a
    simp [Finsupp.indicator]
  rw [hind]
  simp

/-- The coefficient family obtained by iterating the convolution recursion
`k` times: `g` minus the signed kernel applied to the previous iterate over
all nonzero kernel parts. -/
def gradedNovikovBulkRecCoeff (K : M → BulkIndex[d] → (H →ₗ[R] H))
    (g : M → BulkIndex[d] → H) : ℕ → M → BulkIndex[d] → H
  | 0 => fun _ _ => 0
  | k + 1 => fun q μ => g q μ -
      ∑ e ∈ Finset.antidiagonal q, ∑ p ∈ Finset.antidiagonal μ.1,
        ∑ t ∈ μ.2.powerset,
          if e.1 = 0 ∧ p.1 = 0 ∧ t = ∅ then 0
          else oddMonomialSign d (μ.2 \ t) t •
            K e.1 (p.1, t) (gradedNovikovBulkRecCoeff K g k e.2 (p.2, μ.2 \ t))

/-- Invertibility of a convolution operator whose kernel is homogeneous of
degree `0`, locally finite in weight, cancellative in the curve monoid with
positive weights, and the identity at `(0, 0)`: every linear map on the graded
Novikov and bulk completion satisfying the convolution coefficient formula is
bijective. -/
theorem gradedNovikovBulkConvolution_bijective (hwt : ∀ q, 0 ≤ wt q)
    (K : M → BulkIndex[d] → (H →ₗ[R] H))
    (hK : ∀ (q : M) (μ : BulkIndex[d]) (w : ℤ) (v : H), v ∈ GH.piece w →
      K q μ v ∈ GH.piece (w - degM q -
        (CountableSuperPolynomialAlgebra.monomialBidegree d μ).1))
    (hKfin : ∀ B : ℝ, {q : M | wt q < B ∧ ∃ μ, K q μ ≠ 0}.Finite)
    (hK00 : K 0 (0, ∅) = LinearMap.id)
    (hcan : ∀ a b c : M, a + c = b + c → a = b)
    (hwtpos : ∀ q : M, q ≠ 0 → 0 < wt q) :
    ∀ F : gradedNovikovBulkCompletion R H GH M degM wt d →ₗ[R]
        gradedNovikovBulkCompletion R H GH M degM wt d,
      (∀ (f : gradedNovikovBulkCompletion R H GH M degM wt d) (q : M) (mb : BulkIndex[d]),
        gradedNovikovBulkCoeff R H GH M degM wt d q mb (F f) =
          ∑ e ∈ Finset.antidiagonal q, ∑ p ∈ Finset.antidiagonal mb.1,
            ∑ t ∈ mb.2.powerset,
              oddMonomialSign d (mb.2 \ t) t •
                K e.1 (p.1, t)
                  (gradedNovikovBulkCoeff R H GH M degM wt d e.2 (p.2, mb.2 \ t) f)) →
      Function.Bijective F := by
  intro F hF
  have hmeas : ∀ (e : M × M) (q : M)
      (p : (EvenIdx[d] →₀ ℕ) × (EvenIdx[d] →₀ ℕ)) (μ : BulkIndex[d])
      (t : Finset OddIdx[d]),
      e ∈ Finset.antidiagonal q → p ∈ Finset.antidiagonal μ.1 →
      t ∈ μ.2.powerset → (e.1 ≠ 0 ∨ p.1 ≠ 0 ∨ t ≠ ∅) →
      (Finset.antidiagonal e.2).card +
          gradedNovikovBulkMonomialSize d (p.2, μ.2 \ t) <
        (Finset.antidiagonal q).card + gradedNovikovBulkMonomialSize d μ :=
    fun e q p μ t he hp ht hne =>
      gradedNovikovBulkMeasure_lt wt d hwt hwtpos hcan he hp ht hne
  have hsplit : ∀ {α : Type} (s : Finset α) (a : α), a ∈ s → ∀ f : α → H,
      (∑ x ∈ s, f x) = f a + ∑ x ∈ s, (if x = a then 0 else f x) := by
    intro α s a ha f
    have h1 : (∑ x ∈ s, f x) = f a + ∑ x ∈ s.erase a, f x :=
      (Finset.add_sum_erase s f ha).symm
    have h2 : (∑ x ∈ s, (if x = a then (0 : H) else f x)) =
        ∑ x ∈ s.erase a, f x := by
      rw [← Finset.add_sum_erase s (fun x => if x = a then (0 : H) else f x) ha]
      rw [if_pos rfl, zero_add]
      exact Finset.sum_congr rfl (fun x hx => if_neg (Finset.mem_erase.mp hx).1)
    rw [h1, h2]
  have hcoeff_split : ∀ (f : gradedNovikovBulkCompletion R H GH M degM wt d) (q : M)
      (μ : BulkIndex[d]),
      gradedNovikovBulkCoeff R H GH M degM wt d q μ (F f) =
        gradedNovikovBulkCoeff R H GH M degM wt d q μ f +
          ∑ e ∈ Finset.antidiagonal q, ∑ p ∈ Finset.antidiagonal μ.1,
            ∑ t ∈ μ.2.powerset,
              if e.1 = 0 ∧ p.1 = 0 ∧ t = ∅ then 0
              else oddMonomialSign d (μ.2 \ t) t •
                K e.1 (p.1, t)
                  (gradedNovikovBulkCoeff R H GH M degM wt d e.2 (p.2, μ.2 \ t) f) := by
    intro f q μ
    have hprod : ∀ ψ : (M × M) → ((EvenIdx[d] →₀ ℕ) × (EvenIdx[d] →₀ ℕ)) →
        Finset OddIdx[d] → H,
        (∑ e ∈ Finset.antidiagonal q, ∑ p ∈ Finset.antidiagonal μ.1,
            ∑ t ∈ μ.2.powerset, ψ e p t) =
          ∑ x ∈ Finset.antidiagonal q ×ˢ
              (Finset.antidiagonal μ.1 ×ˢ μ.2.powerset), ψ x.1 x.2.1 x.2.2 := by
      intro ψ
      exact ((Finset.sum_product' _ _
          (fun (a : M × M)
            (b : ((EvenIdx[d] →₀ ℕ) × (EvenIdx[d] →₀ ℕ)) × Finset OddIdx[d]) =>
            ψ a b.1 b.2)).trans
        (Finset.sum_congr rfl (fun e _ => Finset.sum_product' _ _
          (fun (b : (EvenIdx[d] →₀ ℕ) × (EvenIdx[d] →₀ ℕ)) (c : Finset OddIdx[d]) =>
            ψ e b c)))).symm
    have hzval : oddMonomialSign d (μ.2 \ ∅) ∅ •
          K 0 (0, ∅) (gradedNovikovBulkCoeff R H GH M degM wt d q (μ.1, μ.2 \ ∅) f) =
        gradedNovikovBulkCoeff R H GH M degM wt d q μ f := by
      rw [Finset.sdiff_empty, oddMonomialSign_empty_right, hK00, Prod.eta]
      simp only [one_zsmul, LinearMap.id_apply]
    have hcond : ∀ x ∈ Finset.antidiagonal q ×ˢ
        (Finset.antidiagonal μ.1 ×ˢ μ.2.powerset),
        (x.1.1 = 0 ∧ x.2.1.1 = 0 ∧ x.2.2 = ∅) ↔ x = ((0, q), (0, μ.1), ∅) := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
      obtain ⟨hx2a, -⟩ := Finset.mem_product.mp hx2
      have h1 : x.1.1 + x.1.2 = q := Finset.mem_antidiagonal.mp hx1
      have h2 : x.2.1.1 + x.2.1.2 = μ.1 := Finset.mem_antidiagonal.mp hx2a
      constructor
      · rintro ⟨ha, hb, hc⟩
        refine Prod.ext (Prod.ext ha ?_) (Prod.ext (Prod.ext hb ?_) hc)
        · rw [ha, zero_add] at h1
          exact h1
        · rw [hb, zero_add] at h2
          exact h2
      · intro hh
        rw [hh]
        exact ⟨rfl, rfl, rfl⟩
    have hz₀ : ((0, q), (0, μ.1), ∅) ∈ Finset.antidiagonal q ×ˢ
        (Finset.antidiagonal μ.1 ×ˢ μ.2.powerset) :=
      Finset.mem_product.mpr ⟨Finset.mem_antidiagonal.mpr (zero_add q),
        Finset.mem_product.mpr ⟨Finset.mem_antidiagonal.mpr (zero_add μ.1),
          Finset.mem_powerset.mpr (Finset.empty_subset μ.2)⟩⟩
    rw [hF f q μ]
    simp only [hprod]
    rw [hsplit _ _ hz₀
      (fun x : (M × M) × ((EvenIdx[d] →₀ ℕ) × (EvenIdx[d] →₀ ℕ)) × Finset OddIdx[d] =>
        oddMonomialSign d (μ.2 \ x.2.2) x.2.2 •
          K x.1.1 (x.2.1.1, x.2.2)
            (gradedNovikovBulkCoeff R H GH M degM wt d x.1.2 (x.2.1.2, μ.2 \ x.2.2) f))]
    rw [hzval]
    congr 1
    exact Finset.sum_congr rfl (fun x hx => by
      by_cases hxx : x = ((0, q), (0, μ.1), ∅)
      · rw [if_pos hxx, if_pos ((hcond x hx).mpr hxx)]
      · rw [if_neg hxx, if_neg (fun hc => hxx ((hcond x hx).mp hc))])
  have hinj0 : ∀ f : gradedNovikovBulkCompletion R H GH M degM wt d,
      F f = 0 → f = 0 := by
    intro f hf
    by_contra hfne_main
    have hex0 : ∃ x : M × BulkIndex[d],
        gradedNovikovBulkCoeff R H GH M degM wt d x.1 x.2 f ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      apply hfne_main
      exact gradedNovikovBulkCoeff_ext R H GH M degM wt d
        (fun q μ => by rw [hcon (q, μ), map_zero])
    obtain ⟨x₀, hx₀⟩ := hex0
    have hex : ∃ n, ∃ x : M × BulkIndex[d],
        (Finset.antidiagonal x.1).card + gradedNovikovBulkMonomialSize d x.2 = n ∧
          gradedNovikovBulkCoeff R H GH M degM wt d x.1 x.2 f ≠ 0 :=
      ⟨_, x₀, rfl, hx₀⟩
    obtain ⟨x, hxN, hxne⟩ := Nat.find_spec hex
    have hxmin : ∀ y : M × BulkIndex[d],
        (Finset.antidiagonal y.1).card + gradedNovikovBulkMonomialSize d y.2 <
          (Finset.antidiagonal x.1).card + gradedNovikovBulkMonomialSize d x.2 →
        gradedNovikovBulkCoeff R H GH M degM wt d y.1 y.2 f = 0 := by
      intro y hy
      by_contra hc
      have hle := Nat.find_min' hex ⟨y, rfl, hc⟩
      omega
    have hFx : gradedNovikovBulkCoeff R H GH M degM wt d x.1 x.2 (F f) = 0 := by
      rw [hf]
      exact map_zero _
    rw [hcoeff_split f x.1 x.2] at hFx
    have hsum0 : (∑ e ∈ Finset.antidiagonal x.1, ∑ p ∈ Finset.antidiagonal x.2.1,
          ∑ t ∈ x.2.2.powerset,
            if e.1 = 0 ∧ p.1 = 0 ∧ t = ∅ then 0
            else oddMonomialSign d (x.2.2 \ t) t •
              K e.1 (p.1, t)
                (gradedNovikovBulkCoeff R H GH M degM wt d e.2 (p.2, x.2.2 \ t) f)) = 0 := by
      apply Finset.sum_eq_zero
      intro e he
      apply Finset.sum_eq_zero
      intro p hp
      apply Finset.sum_eq_zero
      intro t ht
      by_cases hcond : e.1 = 0 ∧ p.1 = 0 ∧ t = ∅
      · rw [if_pos hcond]
      · rw [if_neg hcond]
        have hne : e.1 ≠ 0 ∨ p.1 ≠ 0 ∨ t ≠ ∅ := by
          by_contra hh
          push_neg at hh
          exact hcond hh
        have hlt := hmeas e x.1 p x.2 t he hp ht hne
        have hz : gradedNovikovBulkCoeff R H GH M degM wt d e.2 (p.2, x.2.2 \ t) f = 0 :=
          hxmin (e.2, (p.2, x.2.2 \ t)) hlt
        rw [hz, map_zero, smul_zero]
    rw [hsum0, add_zero] at hFx
    exact hxne hFx
  have hinj : Function.Injective F := by
    intro a b hab
    have h0 : F (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have hh := hinj0 _ h0
    exact sub_eq_zero.mp hh
  have hsurj : Function.Surjective F := by
    intro g
    let GS := (gradedNovikovBulkGrading R H GH M degM d).piece
    let FS : ℕ → Submodule R _ :=
      fun n => (gradedNovikovBulkFiltration R H M wt d n).map
        (gradedNovikovBulkTensorEquiv R (H := H) (M := M) d).toLinearMap
    let hFS : Antitone FS :=
      fun _ _ hmn => Submodule.map_mono
        (gradedNovikovBulkFiltration_antitone R H M wt d hmn)
    have hmem_lof : ∀ (w : ℤ)
        (a : ↥(CategoryTheory.Limits.limit
          (NativeFilteredGradedModuleCompletion.tower GS FS hFS w))),
        (NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm
          (DirectSum.lof R ℤ _ w a) ∈
          gradedNovikovBulkPiece R GH degM wt d w := by
      intro w a
      change (NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm
          (DirectSum.lof R ℤ _ w a) ∈
        NativeFilteredGradedModuleCompletion.piece GS FS hFS w
      refine (NativeFilteredGradedModuleCompletion.mem_piece_iff GS FS hFS w _).mpr ?_
      intro v n hv
      rw [NativeFilteredGradedModuleCompletion.proj_eq_limit_π GS FS hFS v n,
        LinearEquiv.apply_symm_apply, DirectSum.lof_eq_of,
        DirectSum.of_eq_of_ne w v _ hv, map_zero]
      rfl
    let gv : ℤ → gradedNovikovBulkCompletion R H GH M degM wt d :=
      fun v => (NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm
        (DirectSum.lof R ℤ _ v ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS g) v))
    have hgv : ∀ v : ℤ, gv v = (NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm
        (DirectSum.lof R ℤ _ v ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS g) v)) :=
      fun v => rfl
    have hmem_gv : ∀ v : ℤ, gv v ∈ gradedNovikovBulkPiece R GH degM wt d v :=
      fun v => by rw [hgv v]; exact hmem_lof v _
    have h1 : NativeFilteredGradedModuleCompletion.equiv GS FS hFS g =
        ∑ v ∈ (NativeFilteredGradedModuleCompletion.equiv GS FS hFS g).support,
          DirectSum.lof R ℤ _ v ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS g) v) := by
      apply DFinsupp.ext
      intro v
      rw [DirectSum.sum_apply]
      by_cases hv : v ∈ (NativeFilteredGradedModuleCompletion.equiv GS FS hFS g).support
      · rw [Finset.sum_eq_single v]
        · simp [DirectSum.lof_eq_of]
        · intro w' _ hne
          simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne w' v _ (Ne.symm hne)]
        · intro hnot; exact absurd hv hnot
      · rw [DFinsupp.notMem_support_iff.mp hv]
        symm
        refine Finset.sum_eq_zero fun w' hw' => ?_
        simp [DirectSum.lof_eq_of,
          DirectSum.of_eq_of_ne w' v _ (fun h => hv (h.symm ▸ hw'))]
    have hgsum : g = ∑ v ∈ (NativeFilteredGradedModuleCompletion.equiv GS FS hFS g).support,
        gv v := by
      nth_rewrite 1 [← (NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm_apply_apply g]
      nth_rewrite 1 [h1]
      rw [map_sum]
      exact Finset.sum_congr rfl (fun v _ => (hgv v).symm)
    have hrec_succ : ∀ (gf : M → BulkIndex[d] → H) (k : ℕ) (q : M) (μ : BulkIndex[d]),
        gradedNovikovBulkRecCoeff R d K gf (k + 1) q μ =
          gf q μ - ∑ e ∈ Finset.antidiagonal q, ∑ p ∈ Finset.antidiagonal μ.1,
            ∑ t ∈ μ.2.powerset,
              if e.1 = 0 ∧ p.1 = 0 ∧ t = ∅ then 0
              else oddMonomialSign d (μ.2 \ t) t •
                K e.1 (p.1, t) (gradedNovikovBulkRecCoeff R d K gf k e.2 (p.2, μ.2 \ t)) := by
      intro gf k q μ
      simp only [gradedNovikovBulkRecCoeff]
    have hstable : ∀ (gf : M → BulkIndex[d] → H) (k₁ k₂ : ℕ) (x : M × BulkIndex[d]),
        (Finset.antidiagonal x.1).card + gradedNovikovBulkMonomialSize d x.2 < k₁ →
        (Finset.antidiagonal x.1).card + gradedNovikovBulkMonomialSize d x.2 < k₂ →
        gradedNovikovBulkRecCoeff R d K gf k₁ x.1 x.2 =
          gradedNovikovBulkRecCoeff R d K gf k₂ x.1 x.2 := by
      intro gf k₁
      induction k₁ with
      | zero =>
        intro k₂ x h1 _
        exact absurd h1 (Nat.not_lt_zero _)
      | succ k₁ ih =>
        intro k₂ x h1 h2
        cases k₂ with
        | zero => exact absurd h2 (Nat.not_lt_zero _)
        | succ k₂' =>
          rw [hrec_succ gf k₁ x.1 x.2, hrec_succ gf k₂' x.1 x.2]
          congr 1
          apply Finset.sum_congr rfl
          intro e he
          apply Finset.sum_congr rfl
          intro p hp
          apply Finset.sum_congr rfl
          intro t ht
          by_cases hcond : e.1 = 0 ∧ p.1 = 0 ∧ t = ∅
          · rw [if_pos hcond, if_pos hcond]
          · rw [if_neg hcond, if_neg hcond]
            have hne : e.1 ≠ 0 ∨ p.1 ≠ 0 ∨ t ≠ ∅ := by
              by_contra hh
              push_neg at hh
              exact hcond hh
            have hlt := hmeas e x.1 p x.2 t he hp ht hne
            have hrec := ih k₂' (e.2, (p.2, x.2.2 \ t)) (by dsimp only; omega)
              (by dsimp only; omega)
            rw [hrec]
    let c : ℤ → M → BulkIndex[d] → H :=
      fun v q μ => gradedNovikovBulkRecCoeff R d K
        (fun q μ => gradedNovikovBulkCoeff R H GH M degM wt d q μ (gv v))
        ((Finset.antidiagonal q).card + gradedNovikovBulkMonomialSize d μ + 1) q μ
    have hceq : ∀ (v : ℤ) (q : M) (μ : BulkIndex[d]), c v q μ =
        gradedNovikovBulkRecCoeff R d K
          (fun q μ => gradedNovikovBulkCoeff R H GH M degM wt d q μ (gv v))
          ((Finset.antidiagonal q).card + gradedNovikovBulkMonomialSize d μ + 1) q μ :=
      fun v q μ => rfl
    have hc_eq : ∀ (v : ℤ) (q : M) (μ : BulkIndex[d]),
        c v q μ = gradedNovikovBulkCoeff R H GH M degM wt d q μ (gv v) -
          ∑ e ∈ Finset.antidiagonal q, ∑ p ∈ Finset.antidiagonal μ.1,
            ∑ t ∈ μ.2.powerset,
              if e.1 = 0 ∧ p.1 = 0 ∧ t = ∅ then 0
              else oddMonomialSign d (μ.2 \ t) t •
                K e.1 (p.1, t) (c v e.2 (p.2, μ.2 \ t)) := by
      intro v q μ
      rw [hceq v q μ, hrec_succ]
      congr 1
      apply Finset.sum_congr rfl
      intro e he
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro t ht
      by_cases hcond : e.1 = 0 ∧ p.1 = 0 ∧ t = ∅
      · rw [if_pos hcond, if_pos hcond]
      · rw [if_neg hcond, if_neg hcond]
        have hne : e.1 ≠ 0 ∨ p.1 ≠ 0 ∨ t ≠ ∅ := by
          by_contra hh
          push_neg at hh
          exact hcond hh
        have hlt := hmeas e q p μ t he hp ht hne
        have hrec := hstable
          (fun q μ => gradedNovikovBulkCoeff R H GH M degM wt d q μ (gv v))
          ((Finset.antidiagonal q).card + gradedNovikovBulkMonomialSize d μ)
          ((Finset.antidiagonal e.2).card +
            gradedNovikovBulkMonomialSize d (p.2, μ.2 \ t) + 1)
          (e.2, (p.2, μ.2 \ t)) (by dsimp only; omega) (by dsimp only; omega)
        rw [hrec, ← hceq v e.2 (p.2, μ.2 \ t)]
    have hhom_c : ∀ (v : ℤ) (q : M) (μ : BulkIndex[d]),
        c v q μ ∈ GH.piece (v - degM q -
          (CountableSuperPolynomialAlgebra.monomialBidegree d μ).1) := by
      have key : ∀ (k : ℕ) (v : ℤ) (q : M) (μ : BulkIndex[d]),
          (Finset.antidiagonal q).card + gradedNovikovBulkMonomialSize d μ < k →
          c v q μ ∈ GH.piece (v - degM q -
            (CountableSuperPolynomialAlgebra.monomialBidegree d μ).1) := by
        intro k
        induction k with
        | zero =>
          intro v q μ hk
          exact absurd hk (Nat.not_lt_zero _)
        | succ k ih =>
          intro v q μ hk
          rw [hc_eq v q μ]
          refine (GH.piece _).sub_mem ?_ ?_
          · exact gradedNovikovBulkCoeff_mem_piece R GH degM wt d (hmem_gv v) q μ
          · refine (GH.piece _).sum_mem fun e he => (GH.piece _).sum_mem fun p hp =>
              (GH.piece _).sum_mem fun t ht => ?_
            by_cases hcond : e.1 = 0 ∧ p.1 = 0 ∧ t = ∅
            · rw [if_pos hcond]
              exact (GH.piece _).zero_mem
            · rw [if_neg hcond]
              have hne : e.1 ≠ 0 ∨ p.1 ≠ 0 ∨ t ≠ ∅ := by
                by_contra hh
                push_neg at hh
                exact hcond hh
              have hlt := hmeas e q p μ t he hp ht hne
              have hcmem := ih v e.2 (p.2, μ.2 \ t) (by omega)
              have hKmem := hK e.1 (p.1, t) _ _ hcmem
              have hdeg : degM e.1 + degM e.2 = degM q := by
                have hh := congrArg degM (Finset.mem_antidiagonal.mp he)
                rwa [map_add] at hh
              have hbd : ∀ μ' : BulkIndex[d],
                  (CountableSuperPolynomialAlgebra.monomialBidegree d μ').1 =
                    μ'.1.sum (fun a n => (n : ℤ) * (2 - (d a.1 : ℤ))) +
                      μ'.2.sum (fun a => 2 - (d a.1 : ℤ)) :=
                fun μ' => rfl
              have hpq : p.1 + p.2 = μ.1 := Finset.mem_antidiagonal.mp hp
              have ht_sub : t ⊆ μ.2 := Finset.mem_powerset.mp ht
              have hbulk : (CountableSuperPolynomialAlgebra.monomialBidegree d (p.1, t)).1 +
                    (CountableSuperPolynomialAlgebra.monomialBidegree d (p.2, μ.2 \ t)).1 =
                  (CountableSuperPolynomialAlgebra.monomialBidegree d μ).1 := by
                have hsum1 : (p.1.sum fun a n => (n : ℤ) * (2 - (d a.1 : ℤ))) +
                    p.2.sum (fun a n => (n : ℤ) * (2 - (d a.1 : ℤ))) =
                    μ.1.sum (fun a n => (n : ℤ) * (2 - (d a.1 : ℤ))) := by
                  rw [← hpq]
                  exact (Finsupp.sum_add_index (fun a _ => by simp)
                    (fun a _ b₁ b₂ => by push_cast; ring)).symm
                have hdisj : Disjoint t (μ.2 \ t) :=
                  Finset.disjoint_left.mpr
                    (fun a ha1 ha2 => (Finset.mem_sdiff.mp ha2).2 ha1)
                have hsum2 : t.sum (fun a => 2 - (d a.1 : ℤ)) +
                    (μ.2 \ t).sum (fun a => 2 - (d a.1 : ℤ)) =
                    μ.2.sum (fun a => 2 - (d a.1 : ℤ)) := by
                  rw [← Finset.sum_union hdisj, Finset.union_sdiff_of_subset ht_sub]
                rw [hbd, hbd, hbd]
                dsimp only
                omega
              have hidx : (v - degM e.2 -
                    (CountableSuperPolynomialAlgebra.monomialBidegree d (p.2, μ.2 \ t)).1) -
                  degM e.1 -
                  (CountableSuperPolynomialAlgebra.monomialBidegree d (p.1, t)).1 =
                  v - degM q -
                    (CountableSuperPolynomialAlgebra.monomialBidegree d μ).1 := by omega
              rw [hidx] at hKmem
              have hsmem := (GH.piece _).smul_mem (oddMonomialSign d (μ.2 \ t) t : R) hKmem
              rwa [Int.cast_smul_eq_zsmul] at hsmem
      intro v q μ
      exact key _ v q μ (Nat.lt_succ_self _)
    have hfin_c : ∀ (v : ℤ) (n : ℕ),
        {t : M × BulkIndex[d] | c v t.1 t.2 ≠ 0 ∧ wt t.1 < ((n + 1 : ℕ) : ℝ) ∧
          gradedNovikovBulkSurvives d n t.2}.Finite := by
      intro v n
      have hTfin_even : {a' : EvenIdx[d] | a'.1.1 ≤ n + 1}.Finite := by
        apply Set.Finite.preimage (f := fun a' : EvenIdx[d] => a'.1.1) ?_
          (Set.finite_Iic (n + 1))
        intro a1 _ a2 _ h
        exact Subtype.ext (Subtype.ext h)
      have hTfin_odd : {a' : OddIdx[d] | a'.1.1 ≤ n + 1}.Finite := by
        apply Set.Finite.preimage (f := fun a' : OddIdx[d] => a'.1.1) ?_
          (Set.finite_Iic (n + 1))
        intro a1 _ a2 _ h
        exact Subtype.ext (Subtype.ext h)
      have hP1fin : {p1 : EvenIdx[d] →₀ ℕ | (∀ a, a.1.1 ≤ n + 1 → p1 a < n + 1) ∧
          (∀ a, n + 1 < a.1.1 → p1 a = 0)}.Finite := by
        haveI : Fintype {a' : EvenIdx[d] // a'.1.1 ≤ n + 1} := hTfin_even.fintype
        haveI : Finite {a' : EvenIdx[d] // a'.1.1 ≤ n + 1} := Finite.of_fintype _
        apply Set.Finite.of_finite_image
          (f := fun p1 (a' : {a' : EvenIdx[d] // a'.1.1 ≤ n + 1}) => p1 a'.1) ?_ ?_
        · apply Set.Finite.subset (Set.Finite.pi (fun _ => Set.finite_Iio (n + 1)))
          rintro _ ⟨p1, hp1, rfl⟩
          rw [Set.mem_univ_pi]
          intro a'
          exact Set.mem_Iio.mpr (hp1.1 a'.1 a'.2)
        · intro f1 hf1 f2 hf2 h
          ext a
          by_cases ha : a.1.1 ≤ n + 1
          · exact congrFun h ⟨a, ha⟩
          · have h1 : f1 a = 0 := hf1.2 a (by omega)
            have h2 : f2 a = 0 := hf2.2 a (by omega)
            rw [h1, h2]
      have hOddfin : {t : Finset OddIdx[d] | ∀ a ∈ t, a.1.1 ≤ n + 1}.Finite := by
        haveI : Fintype {a' : OddIdx[d] // a'.1.1 ≤ n + 1} := hTfin_odd.fintype
        apply Set.Finite.subset
          (Finset.finite_toSet ((Set.toFinset {a' : OddIdx[d] | a'.1.1 ≤ n + 1}).powerset))
        intro t ht
        exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr (fun a ha =>
          Set.mem_toFinset.mpr (ht a ha)))
      have hE1fin : {e1 : M | wt e1 < ((n + 1 : ℕ) : ℝ) ∧ ∃ μ, K e1 μ ≠ 0}.Finite :=
        hKfin _
      obtain ⟨δ, hδpos, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ e1 : M, e1 ≠ 0 →
          (∃ μ, K e1 μ ≠ 0) → wt e1 < ((n + 1 : ℕ) : ℝ) → δ ≤ wt e1 := by
        by_cases hne : ∃ e1 : M, e1 ≠ 0 ∧ (∃ μ, K e1 μ ≠ 0) ∧
            wt e1 < ((n + 1 : ℕ) : ℝ)
        · obtain ⟨e₀, he₀ne, he₀K, he₀wt⟩ := hne
          have hSne : ((hE1fin.toFinset.filter (fun e1 => e1 ≠ 0)).image wt).Nonempty :=
            ⟨wt e₀, Finset.mem_image.mpr ⟨e₀, Finset.mem_filter.mpr
              ⟨(hE1fin.mem_toFinset).mpr ⟨he₀wt, he₀K⟩, he₀ne⟩, rfl⟩⟩
          refine ⟨((hE1fin.toFinset.filter (fun e1 => e1 ≠ 0)).image wt).min' hSne, ?_, ?_⟩
          · have hmin_mem := Finset.min'_mem
              ((hE1fin.toFinset.filter (fun e1 => e1 ≠ 0)).image wt) hSne
            obtain ⟨e1, he1, heq⟩ := Finset.mem_image.mp hmin_mem
            rw [Finset.mem_filter] at he1
            rw [← heq]
            exact hwtpos e1 he1.2
          · intro e1 he1ne he1K he1wt
            exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨e1,
              Finset.mem_filter.mpr ⟨(hE1fin.mem_toFinset).mpr ⟨he1wt, he1K⟩, he1ne⟩,
              rfl⟩)
        · exact ⟨1, one_pos, fun e1 he1ne he1K he1wt =>
            absurd ⟨e1, he1ne, he1K, he1wt⟩ hne⟩
      obtain ⟨B₀, hB₀⟩ : ∃ B₀ : ℕ, ∀ μ : BulkIndex[d],
          gradedNovikovBulkSurvives d n μ → gradedNovikovBulkMonomialSize d μ ≤ B₀ := by
        have hfinμ : {μ : BulkIndex[d] | gradedNovikovBulkSurvives d n μ}.Finite := by
          apply Set.Finite.subset (hP1fin.prod hOddfin)
          intro μ hμ
          have hμ' := (gradedNovikovBulkSurvives_iff d n μ).mp hμ
          exact Set.mem_prod.mpr
            ⟨⟨fun a ha => (hμ'.1 a).1 ha, fun a ha => (hμ'.1 a).2 ha⟩,
              fun a ha => (hμ'.2 a ha).1⟩
        obtain ⟨B₀, hB₀⟩ := (hfinμ.image
          (gradedNovikovBulkMonomialSize d)).bddAbove
        exact ⟨B₀, fun μ hμ => hB₀ (Set.mem_image_of_mem _ hμ)⟩
      have hcases : ∀ t : M × BulkIndex[d], c v t.1 t.2 ≠ 0 →
          gradedNovikovBulkCoeff R H GH M degM wt d t.1 t.2 (gv v) ≠ 0 ∨
          ∃ (e : M × M) (p : (EvenIdx[d] →₀ ℕ) × (EvenIdx[d] →₀ ℕ))
            (u : Finset OddIdx[d]),
            e ∈ Finset.antidiagonal t.1 ∧ p ∈ Finset.antidiagonal t.2.1 ∧
            u ∈ t.2.2.powerset ∧ ¬(e.1 = 0 ∧ p.1 = 0 ∧ u = ∅) ∧
            oddMonomialSign d (t.2.2 \ u) u • K e.1 (p.1, u)
              (c v e.2 (p.2, t.2.2 \ u)) ≠ 0 := by
        intro t hcne
        by_cases hcoeff : gradedNovikovBulkCoeff R H GH M degM wt d t.1 t.2 (gv v) ≠ 0
        · exact Or.inl hcoeff
        · right
          by_contra hex
          apply hcne
          rw [hc_eq v t.1 t.2]
          have hsum0 : (∑ e ∈ Finset.antidiagonal t.1,
                ∑ p ∈ Finset.antidiagonal t.2.1, ∑ u ∈ t.2.2.powerset,
                if e.1 = 0 ∧ p.1 = 0 ∧ u = ∅ then 0
                else oddMonomialSign d (t.2.2 \ u) u •
                  K e.1 (p.1, u) (c v e.2 (p.2, t.2.2 \ u))) = 0 := by
            apply Finset.sum_eq_zero
            intro e he
            apply Finset.sum_eq_zero
            intro p hp
            apply Finset.sum_eq_zero
            intro u hu
            by_cases hcond : e.1 = 0 ∧ p.1 = 0 ∧ u = ∅
            · rw [if_pos hcond]
            · rw [if_neg hcond]
              by_contra hterm
              exact hex ⟨e, p, u, he, hp, hu, hcond, hterm⟩
          rw [hsum0, sub_zero]
          exact not_not.mp hcoeff
      have hbudlt : ∀ (t : M × BulkIndex[d]) (e : M × M)
          (p : (EvenIdx[d] →₀ ℕ) × (EvenIdx[d] →₀ ℕ)) (u : Finset OddIdx[d]),
          e ∈ Finset.antidiagonal t.1 → p ∈ Finset.antidiagonal t.2.1 →
          u ∈ t.2.2.powerset → ¬(e.1 = 0 ∧ p.1 = 0 ∧ u = ∅) →
          oddMonomialSign d (t.2.2 \ u) u • K e.1 (p.1, u)
            (c v e.2 (p.2, t.2.2 \ u)) ≠ 0 →
          wt t.1 < ((n + 1 : ℕ) : ℝ) →
          Nat.floor (wt e.2 / δ) + gradedNovikovBulkMonomialSize d (p.2, t.2.2 \ u) <
            Nat.floor (wt t.1 / δ) + gradedNovikovBulkMonomialSize d t.2 := by
        intro t e p u he hp hu hcond hterm hwt_t
        have heq : e.1 + e.2 = t.1 := Finset.mem_antidiagonal.mp he
        have hpq : p.1 + p.2 = t.2.1 := Finset.mem_antidiagonal.mp hp
        have husub : u ⊆ t.2.2 := Finset.mem_powerset.mp hu
        have hwt_sum : wt e.1 + wt e.2 = wt t.1 := by
          have hh := congrArg wt heq
          rwa [map_add] at hh
        by_cases he1 : e.1 = 0
        · have hne' : p.1 ≠ 0 ∨ u ≠ ∅ := by
            by_contra hh
            push_neg at hh
            exact hcond ⟨he1, hh.1, hh.2⟩
          have hsize_lt := gradedNovikovBulkMonomialSize_sdiff_lt d hpq husub hne'
          rw [Prod.eta] at hsize_lt
          have hwteq : wt e.2 = wt t.1 := by
            rw [he1, map_zero, zero_add] at hwt_sum
            exact hwt_sum
          rw [hwteq]
          omega
        · have hKne : K e.1 (p.1, u) ≠ 0 := by
            intro hh
            apply hterm
            rw [hh]
            simp
          have hδle : δ ≤ wt e.1 :=
            hδ e.1 he1 ⟨(p.1, u), hKne⟩ (by have hh := hwt e.2; linarith)
          have hsize_le := gradedNovikovBulkMonomialSize_sdiff_le d hpq
            (μ₂ := t.2.2) (t := u)
          rw [Prod.eta] at hsize_le
          have hfloor : Nat.floor (wt e.2 / δ) < Nat.floor (wt t.1 / δ) := by
            have hδne : δ ≠ 0 := ne_of_gt hδpos
            have h1 : wt e.2 / δ + 1 ≤ wt t.1 / δ := by
              have heq2 : wt e.2 / δ + 1 = (wt e.2 + δ) / δ := by
                rw [add_div, div_self hδne]
              rw [heq2]
              exact div_le_div_of_nonneg_right (by linarith) hδpos.le
            have h2 := Nat.floor_mono h1
            rw [Nat.floor_add_one (div_nonneg (hwt e.2) hδpos.le)] at h2
            omega
          omega
      have hbudget : ∀ D : ℕ, {t : M × BulkIndex[d] | c v t.1 t.2 ≠ 0 ∧
          wt t.1 < ((n + 1 : ℕ) : ℝ) ∧ gradedNovikovBulkSurvives d n t.2 ∧
          Nat.floor (wt t.1 / δ) + gradedNovikovBulkMonomialSize d t.2 ≤ D}.Finite := by
        intro D
        induction D with
        | zero =>
          apply Set.Finite.subset
            (gradedNovikovBulkCoeff_support_finite R GH degM wt d (gv v) n)
          intro t ht
          obtain ⟨hcne, hwt_t, hsurv_t, hbud⟩ := ht
          refine ⟨?_, hwt_t, hsurv_t⟩
          rcases hcases t hcne with hcoeff | ⟨e, p, u, he, hp, hu, hcond, hterm⟩
          · exact hcoeff
          · exfalso
            have hlt := hbudlt t e p u he hp hu hcond hterm hwt_t
            omega
        | succ D ih =>
          apply Set.Finite.subset
            ((gradedNovikovBulkCoeff_support_finite R GH degM wt d (gv v) n).union
              ((hE1fin.prod (ih.prod (hP1fin.prod hOddfin))).image
                (fun u : M × (M × BulkIndex[d]) × (EvenIdx[d] →₀ ℕ) ×
                    Finset OddIdx[d] =>
                  (u.1 + u.2.1.1, (u.2.2.1 + u.2.1.2.1, u.2.2.2 ∪ u.2.1.2.2)))))
          intro t ht
          obtain ⟨hcne, hwt_t, hsurv_t, hbud⟩ := ht
          rcases hcases t hcne with hcoeff | ⟨e, p, u, he, hp, hu, hcond, hterm⟩
          · exact Or.inl ⟨hcoeff, hwt_t, hsurv_t⟩
          · right
            have heq : e.1 + e.2 = t.1 := Finset.mem_antidiagonal.mp he
            have hpq : p.1 + p.2 = t.2.1 := Finset.mem_antidiagonal.mp hp
            have husub : u ⊆ t.2.2 := Finset.mem_powerset.mp hu
            have hKne : K e.1 (p.1, u) ≠ 0 := fun hh => hterm (by rw [hh]; simp)
            have hwt_sum : wt e.1 + wt e.2 = wt t.1 := by
              have hh := congrArg wt heq
              rwa [map_add] at hh
            have hsurv_t' := (gradedNovikovBulkSurvives_iff d n t.2).mp hsurv_t
            have hsurv2 : gradedNovikovBulkSurvives d n (p.2, t.2.2 \ u) := by
              refine (gradedNovikovBulkSurvives_iff d n (p.2, t.2.2 \ u)).mpr ⟨?_, ?_⟩
              · intro a'
                have hle : p.2 a' ≤ t.2.1 a' := by
                  have h1 : p.1 a' + p.2 a' = t.2.1 a' := by
                    simpa using congrFun (congrArg DFunLike.coe hpq) a'
                  omega
                constructor
                · intro h1
                  have h2 := (hsurv_t'.1 a').1 h1
                  dsimp only
                  omega
                · intro h1
                  have h2 := (hsurv_t'.1 a').2 h1
                  dsimp only
                  omega
              · intro a' ha'
                exact hsurv_t'.2 a' (Finset.mem_sdiff.mp ha').1
            have hp1mem : p.1 ∈ {p1 : EvenIdx[d] →₀ ℕ |
                (∀ a, a.1.1 ≤ n + 1 → p1 a < n + 1) ∧
                (∀ a, n + 1 < a.1.1 → p1 a = 0)} := by
              constructor
              · intro a' h1
                have hle : p.1 a' ≤ t.2.1 a' := by
                  have h1' : p.1 a' + p.2 a' = t.2.1 a' := by
                    simpa using congrFun (congrArg DFunLike.coe hpq) a'
                  omega
                have h2 := (hsurv_t'.1 a').1 h1
                omega
              · intro a' h1
                have hle : p.1 a' + p.2 a' = t.2.1 a' := by
                  simpa using congrFun (congrArg DFunLike.coe hpq) a'
                have h2 := (hsurv_t'.1 a').2 h1
                omega
            have hcne2 : c v e.2 (p.2, t.2.2 \ u) ≠ 0 :=
              fun hh => hterm (by rw [hh, map_zero, smul_zero])
            have hbud2 : Nat.floor (wt e.2 / δ) +
                gradedNovikovBulkMonomialSize d (p.2, t.2.2 \ u) ≤ D := by
              have hlt := hbudlt t e p u he hp hu hcond hterm hwt_t
              omega
            refine ⟨(e.1, (e.2, (p.2, t.2.2 \ u)), p.1, u), ⟨?_, ?_, hp1mem, ?_⟩, ?_⟩
            · refine ⟨?_, (p.1, u), hKne⟩
              have hh := hwt e.2
              linarith
            · exact ⟨hcne2, by have hh := hwt e.1; linarith, hsurv2, hbud2⟩
            · intro a' ha'
              exact (hsurv_t'.2 a' (husub ha')).1
            · exact Prod.ext heq (Prod.ext hpq (Finset.union_sdiff_of_subset husub))
      have hD0 : ∀ t : M × BulkIndex[d], c v t.1 t.2 ≠ 0 →
          wt t.1 < ((n + 1 : ℕ) : ℝ) → gradedNovikovBulkSurvives d n t.2 →
          Nat.floor (wt t.1 / δ) + gradedNovikovBulkMonomialSize d t.2 ≤
            Nat.floor (((n + 1 : ℕ) : ℝ) / δ) + B₀ := by
        intro t _ hwt_t hsurv_t
        have hfloor : Nat.floor (wt t.1 / δ) ≤ Nat.floor (((n + 1 : ℕ) : ℝ) / δ) :=
          Nat.floor_mono (div_le_div_of_nonneg_right hwt_t.le hδpos.le)
        have hsize := hB₀ t.2 hsurv_t
        omega
      apply Set.Finite.subset (hbudget (Nat.floor (((n + 1 : ℕ) : ℝ) / δ) + B₀))
      intro t ht
      exact ⟨ht.1, ht.2.1, ht.2.2, hD0 t ht.1 ht.2.1 ht.2.2⟩
    have hexists : ∀ v : ℤ, ∃ fv : gradedNovikovBulkCompletion R H GH M degM wt d,
        ∀ q μ, gradedNovikovBulkCoeff R H GH M degM wt d q μ fv = c v q μ :=
      fun v => (gradedNovikovBulkCompletion_existsUnique_of_coeff R GH degM wt d v (c v)
        (hhom_c v) (hfin_c v)).exists
    choose fv hfv using hexists
    have hFfv : ∀ v : ℤ, F (fv v) = gv v := by
      intro v
      apply gradedNovikovBulkCoeff_ext R H GH M degM wt d
      intro q μ
      rw [hcoeff_split (fv v) q μ]
      simp only [hfv v]
      rw [hc_eq v q μ]
      exact sub_add_cancel _ _
    refine ⟨∑ v ∈ (NativeFilteredGradedModuleCompletion.equiv GS FS hFS g).support,
      fv v, ?_⟩
    calc F (∑ v ∈ (NativeFilteredGradedModuleCompletion.equiv GS FS hFS g).support, fv v) =
          ∑ v ∈ (NativeFilteredGradedModuleCompletion.equiv GS FS hFS g).support,
            F (fv v) := map_sum _ _ _
      _ = ∑ v ∈ (NativeFilteredGradedModuleCompletion.equiv GS FS hFS g).support,
            gv v := Finset.sum_congr rfl (fun v _ => hFfv v)
      _ = g := hgsum.symm
  exact ⟨hinj, hsurj⟩

end HodgeAtoms
