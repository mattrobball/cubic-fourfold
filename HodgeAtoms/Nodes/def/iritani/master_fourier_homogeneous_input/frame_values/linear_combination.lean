module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.convolution_value
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.linear_sum
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.linear_action.api

public section

namespace HodgeAtoms

/-- The pairs of an index and a power of the variable at which a finitely supported family of
polynomials has a nonzero coefficient are finite in number. -/
private theorem finsupp_polynomial_coeff_finite {K : Type} (P : K →₀ Polynomial ℂ) :
    {q : K × ℕ | (P q.1).coeff q.2 ≠ 0}.Finite := by
  classical
  refine Set.Finite.subset
    (P.support.biUnion fun k => (P k).support.image fun n => (k, n)).finite_toSet ?_
  rintro ⟨k, n⟩ h
  have h' : (P k).coeff n ≠ 0 := h
  refine Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨k, Finsupp.mem_support_iff.2 fun h0 => h' ?_,
    Finset.mem_image.2 ⟨n, Polynomial.mem_support_iff.2 h', rfl⟩⟩)
  rw [h0, Polynomial.coeff_zero]

/-- The splittings of a finitely supported exponent into two are finite in number. -/
private theorem finite_exponent_splittings {J : Type} (m : J →₀ ℕ) :
    Finite {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m} := by
  classical
  refine Finite.of_injective
    (fun s => (⟨s.1, Finset.mem_antidiagonal.2 s.2⟩ : Finset.antidiagonal m)) fun a b h => ?_
  exact Subtype.ext (congrArg (fun t => t.1) h)

/-- A series of scalars times a finite family of polynomials, as an input family: the power of the
loop variable of the scalar is recorded in the second index. -/
theorem exists_scalarMultipleInput {D M I : Type} (c : D → M → Polynomial ℂ)
    (r : I →₀ Polynomial ℂ) :
    ∃ pc : D → M → ((I × ℕ) →₀ Polynomial ℂ),
      ∀ d m a n, pc d m (a, n) = Polynomial.C ((c d m).coeff n) * r a := by
  classical
  refine ⟨fun d m => Finsupp.onFinset (r.support ×ˢ (c d m).support)
    (fun q => Polynomial.C ((c d m).coeff q.2) * r q.1) fun q hq => ?_, fun _ _ _ _ => rfl⟩
  rw [Finset.mem_product, Finsupp.mem_support_iff, Polynomial.mem_support_iff]
  exact ⟨fun h => hq (by rw [h, mul_zero]), fun h => hq (by rw [h, map_zero, zero_mul])⟩

open scoped Classical in
/-- Convolution with a family of values supported in a cone is linear over scalar series: the
value of a finite sum of scalar multiples of constant inputs is the sum of the values of the
summands, and each of these is the scalar action on the value of the constant input. -/
theorem fourierConvolutionValue_linear_combination {L D I J H ι : Type} [AddCommGroup L]
    [AddCommMonoid D] [LinearOrder J] [Ring H] [Algebra ℂ H] [Fintype ι] (bulk : J → ℤ)
    (coord : D → L) (hcoord0 : coord 0 = 0) (cone : Set L)
    (hcone : ∀ l, {d : D | l - coord d ∈ cone}.Finite)
    (f : I × ℕ → L → (J →₀ ℕ) → Polynomial H) (hf : ∀ a l m, l ∉ cone → f a l m = 0)
    (r : ι → I →₀ Polynomial ℂ) (c : ι → D → (J →₀ ℕ) → Polynomial ℂ)
    (scalar : ι → L → (J →₀ ℕ) → Polynomial ℂ)
    (hscalar : ∀ i, FourierCoefficientReindex coord (c i) (scalar i))
    (pc : ι → D → (J →₀ ℕ) → ((I × ℕ) →₀ Polynomial ℂ))
    (hpc : ∀ i d m a n, pc i d m (a, n) = Polynomial.C ((c i d m).coeff n) * r i a)
    (p : D → (J →₀ ℕ) → ((I × ℕ) →₀ Polynomial ℂ))
    (hp : ∀ d m a n, p d m (a, n) = ∑ i, Polynomial.C ((c i d m).coeff n) * r i a) :
    (∀ l m, FourierConvolutionValue bulk coord f p l m =
      ∑ i, FourierConvolutionValue bulk coord f (pc i) l m) ∧
    ∀ i, FourierChamberScalarAction bulk (scalar i)
      (FourierConvolutionValue bulk coord f
        (fun d m => if d = 0 ∧ m = 0 then Finsupp.mapDomain (fun a => (a, 0)) (r i) else 0))
      (FourierConvolutionValue bulk coord f (pc i)) := by
  have hzero : ∀ (z : ℂ) (n : ℕ) (a : I × ℕ) (l : L) (m : J →₀ ℕ), l ∉ cone →
      z • ((Polynomial.X : Polynomial H) ^ n * f a l m) = 0 := by
    intro z n a l m hl
    rw [hf a l m hl, mul_zero, smul_zero]
  have hsplit : ∀ (l : L) (m : J →₀ ℕ),
      {s : D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m} | l - coord s.1 ∈ cone}.Finite := by
    intro l m
    haveI := finite_exponent_splittings m
    exact ((hcone l).prod Set.finite_univ).subset fun s hs => ⟨hs, trivial⟩
  refine ⟨masterFourierHomogeneousInput_linear_sum bulk coord f r c pc hpc p hp ?_ ?_, fun i =>
    masterFourierHomogeneousInput_linear_action bulk coord hcoord0 f (r i) (c i) (scalar i)
      (hscalar i) (pc i) (hpc i) ?_ ?_ ?_⟩
  · intro i d m1 l2 m2
    refine (finsupp_polynomial_coeff_finite (pc i d m1)).subset fun q hq h0 => hq ?_
    exact (congrArg (fun z : ℂ => z • ((Polynomial.X : Polynomial H) ^ q.1.2 *
      f (q.1.1, q.2) l2 m2)) h0).trans (zero_smul ℂ _)
  · intro i l m
    refine (hsplit l m).subset fun s hs => ?_
    by_contra hnot
    exact hs (finsum_eq_zero_of_forall_eq_zero fun q => hzero _ _ _ _ _ hnot)
  · intro l2 m2
    refine ((finsupp_polynomial_coeff_finite (r i)).image fun q => ((q.1, 0), q.2)).subset ?_
    rintro ⟨⟨a, n⟩, k⟩ hq
    by_cases hn : n = 0
    · subst hn
      refine ⟨(a, k), fun h0 => hq ?_, rfl⟩
      have h1 : (if (0 : ℕ) = 0 then r i a else 0).coeff k = 0 := by
        rw [if_pos rfl]
        exact h0
      exact (congrArg (fun z : ℂ => z • ((Polynomial.X : Polynomial H) ^ 0 *
        f (a, k) l2 m2)) h1).trans (zero_smul ℂ _)
    · refine absurd ?_ hq
      have h1 : (if n = 0 then r i a else 0).coeff k = 0 := by
        rw [if_neg hn, Polynomial.coeff_zero]
      exact (congrArg (fun z : ℂ => z • ((Polynomial.X : Polynomial H) ^ n *
        f (a, k) l2 m2)) h1).trans (zero_smul ℂ _)
  · intro l m
    refine (Set.Finite.biUnion (hsplit l m) fun s _ =>
      (finsupp_polynomial_coeff_finite (pc i s.1 s.2.1.1)).image (Prod.mk s)).subset ?_
    rintro ⟨s, q⟩ hq
    refine Set.mem_biUnion (x := s) ?_ ⟨q, fun h0 => hq ?_, rfl⟩
    · by_contra hnot
      exact hq ((congrArg _ (hzero _ _ _ _ _ hnot)).trans (smul_zero _))
    · exact (congrArg _ ((congrArg (fun z : ℂ => z • ((Polynomial.X : Polynomial H) ^ q.1.2 *
        f (q.1.1, q.2) (l - coord s.1) s.2.1.2)) h0).trans (zero_smul ℂ _))).trans (smul_zero _)
  · intro l m
    refine ((hsplit l m).image fun s : D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m} =>
      ((coord s.1, s.2.1.1), (l - coord s.1, s.2.1.2))).subset ?_
    rintro ⟨⟨l1, m1⟩, ⟨l2, m2⟩⟩ ⟨hl, hm, ⟨d, hd, -⟩, q, hq⟩
    have hd' : coord d = l1 := hd
    have hl' : l1 + l2 = l := hl
    have hl2 : l - coord d = l2 := by rw [hd', ← hl', add_sub_cancel_left]
    refine ⟨(d, ⟨(m1, m2), hm⟩), ?_, ?_⟩
    · by_contra hnot
      have hnot' : l2 ∉ cone := fun h => hnot (show l - coord d ∈ cone by rw [hl2]; exact h)
      exact hq (hzero _ _ _ _ _ hnot')
    · exact Prod.ext (Prod.ext hd' rfl) (Prod.ext hl2 rfl)

end HodgeAtoms
