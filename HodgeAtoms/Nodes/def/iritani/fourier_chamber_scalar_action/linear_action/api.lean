module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
import all HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.convolution_value
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.finsum_prod
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
import all HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.fibre_pushforward_public.fibreSum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.monotone.api
import TauCeti.Algebra.BigOperators.Finprod

public section

namespace HodgeAtoms

open scoped Classical in
/-- Linearity of the convolution value in the scalar action: the convolution value of the input
`pc` built from a constant input by scalar series `c` is the chamber scalar action of the
reindexed scalars on the convolution value of the constant input, under the stated finite support
hypotheses for the constant-input inner sums, for the curve-class and input-index products, and
for the action pairs (curve class in the support of `c` with a nonzero constant-input summand). -/
@[blueprint "master_fourier_homogeneous_input_linear_action"]
theorem masterFourierHomogeneousInput_linear_action {L D I J H : Type} [AddCommGroup L]
    [AddCommMonoid D] [LinearOrder J] [Ring H] [Algebra ℂ H] (bulk : J → ℤ) (coord : D → L)
    (hcoord0 : coord 0 = 0) (f : I × ℕ → L → (J →₀ ℕ) → Polynomial H)
    (r : I →₀ Polynomial ℂ) (c : D → (J →₀ ℕ) → Polynomial ℂ)
    (scalar : L → (J →₀ ℕ) → Polynomial ℂ)
    (hscalar : FourierCoefficientReindex coord c scalar)
    (pc : D → (J →₀ ℕ) → ((I × ℕ) →₀ Polynomial ℂ))
    (hpc : ∀ d m a n, pc d m (a, n) = Polynomial.C ((c d m).coeff n) * r a)
    (hfin_qconst : ∀ l2 m2, Function.HasFiniteSupport
      (fun q : (I × ℕ) × ℕ => ((if q.1.2 = 0 then r q.1.1 else 0).coeff q.2) •
        ((Polynomial.X : Polynomial H) ^ q.1.2 * f (q.1.1, q.2) l2 m2)))
    (hfin_sq : ∀ l m, Function.HasFiniteSupport
      (fun p : (D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m}) × ((I × ℕ) × ℕ) =>
        (bulkKoszulSign bulk (p.1.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
            p.1.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
          (((pc p.1.1 p.1.2.1.1 p.2.1).coeff p.2.2) •
            ((Polynomial.X : Polynomial H) ^ p.2.1.2 *
              f (p.2.1.1, p.2.2) (l - coord p.1.1) p.1.2.1.2))))
    (hfin_t : ∀ l m, {t : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) |
        t.1.1 + t.2.1 = l ∧ t.1.2 + t.2.2 = m ∧
        (∃ d, coord d = t.1.1 ∧ c d t.1.2 ≠ 0) ∧
        (∃ q : (I × ℕ) × ℕ, ((if q.1.2 = 0 then r q.1.1 else 0).coeff q.2) •
          ((Polynomial.X : Polynomial H) ^ q.1.2 * f (q.1.1, q.2) t.2.1 t.2.2) ≠ 0)}.Finite) :
    FourierChamberScalarAction bulk scalar
      (FourierConvolutionValue bulk coord f
        (fun d m => if d = 0 ∧ m = 0 then Finsupp.mapDomain (fun a => (a, 0)) r else 0))
      (FourierConvolutionValue bulk coord f pc) := by
  have hfinprod : ∀ {α β : Type} (s : Set α) (t : Set β), s.Finite → t.Finite →
      (s ×ˢ t).Finite := by
    intro α β s t hs ht
    have heq : s ×ˢ t = ↑(hs.toFinset ×ˢ ht.toFinset) := by
      ext ⟨a, b⟩
      simp [Set.Finite.mem_toFinset hs, Set.Finite.mem_toFinset ht]
    rw [heq]; exact Finset.finite_toSet _
  have hmapdom : ∀ (a : I) (n : ℕ),
      (Finsupp.mapDomain (fun a => (a, 0)) r) (a, n) = if n = 0 then r a else 0 := by
    intro a n
    classical
    rw [Finsupp.mapDomain_apply]
    by_cases hn : n = 0
    · subst hn
      rw [if_pos rfl]
      rw [Finsupp.sum_eq_single a (fun b _ hb => by simp [hb]) (fun _ => by simp)]
      simp
    · rw [if_neg hn]
      simp [hn]
  have hsign0 : ∀ m' : J →₀ ℕ, bulkKoszulSign bulk
      ((0 : J →₀ ℕ).toMultiset.sort (fun a b : J => a ≤ b) ++
        m'.toMultiset.sort (fun a b : J => a ≤ b)).get = 1 := by
    intro m'
    have hs : ((0 : J →₀ ℕ).toMultiset.sort (fun a b : J => a ≤ b) ++
        m'.toMultiset.sort (fun a b : J => a ≤ b)) =
        m'.toMultiset.sort (fun a b : J => a ≤ b) := by simp
    rw [hs]
    exact bulkKoszulSign_of_monotone bulk _ (List.pairwise_iff_get.mp (Multiset.pairwise_sort _ _))
  have hCsmul : ∀ (x : ℂ) (Y : Polynomial H),
      (Polynomial.C (algebraMap ℂ H x) : Polynomial H) * Y = x • Y := by
    intro x Y
    simp [Algebra.smul_def]
  have hconst : ∀ l2 m2, FourierConvolutionValue bulk coord f
        (fun d m => if d = 0 ∧ m = 0 then Finsupp.mapDomain (fun a => (a, 0)) r else 0) l2 m2 =
      if ∃ j, Odd (bulk j) ∧ 1 < m2 j then 0 else
        ∑ᶠ q : (I × ℕ) × ℕ, ((if q.1.2 = 0 then r q.1.1 else 0).coeff q.2) •
          ((Polynomial.X : Polynomial H) ^ q.1.2 * f (q.1.1, q.2) l2 m2) := by
    intro l2 m2
    rw [fourierConvolutionValue_def]
    by_cases hb2 : ∃ j, Odd (bulk j) ∧ 1 < m2 j
    · rw [if_pos hb2, if_pos hb2]
    · rw [if_neg hb2, if_neg hb2]
      have hsingle : ∀ s : D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m2},
          s ≠ (0, ⟨(0, m2), zero_add m2⟩) →
          (bulkKoszulSign bulk (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
              s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
            (∑ᶠ q : (I × ℕ) × ℕ,
              (((fun d m => if d = 0 ∧ m = 0 then
                  Finsupp.mapDomain (fun a => (a, 0)) r else 0) s.1 s.2.1.1 q.1).coeff q.2) •
                ((Polynomial.X : Polynomial H) ^ q.1.2 *
                  f (q.1.1, q.2) (l2 - coord s.1) s.2.1.2)) = 0 := by
        intro s hs
        have hne : ¬ (s.1 = 0 ∧ s.2.1.1 = 0) := by
          rintro ⟨hd, hm1⟩
          apply hs
          have hm2 : s.2.1.2 = m2 := by
            have h := s.2.2
            rw [hm1, zero_add] at h
            exact h
          exact Prod.ext hd (Subtype.ext (Prod.ext hm1 hm2))
        have hzero : (fun d m => if d = 0 ∧ m = 0 then
            Finsupp.mapDomain (fun a => (a, 0)) r else (0 : (I × ℕ) →₀ Polynomial ℂ))
            s.1 s.2.1.1 = 0 := if_neg hne
        rw [finsum_eq_zero_of_forall_eq_zero (fun q => by simp [hzero]), smul_zero]
      rw [finsum_eq_single _ (0, ⟨(0, m2), zero_add m2⟩) hsingle]
      have hsign_at : bulkKoszulSign bulk
          (((0 : J →₀ ℕ).toMultiset.sort (fun a b : J => a ≤ b) ++
            m2.toMultiset.sort (fun a b : J => a ≤ b))).get = 1 := hsign0 m2
      rw [hsign_at, one_smul, hcoord0, sub_zero]
      apply finsum_congr
      rintro ⟨⟨a, n⟩, k⟩
      dsimp only
      rw [if_pos ⟨rfl, rfl⟩, hmapdom a n]
  have hscal : ∀ l1 m1, (scalar l1 m1).map (algebraMap ℂ H) =
      ∑ᶠ d, (if coord d = l1 then (c d m1).map (algebraMap ℂ H) else 0) := by
    intro l1 m1
    obtain ⟨hfib, hseq⟩ := hscalar l1 m1
    have hf : ({d | coord d = l1} ∩ Function.support (c · m1)).Finite := by
      apply Set.Finite.subset hfib
      rintro d ⟨hdcoord, hdne⟩
      rw [Function.mem_support] at hdne
      exact ⟨hdcoord, hdne⟩
    have hfinset : (scalar l1 m1).map (algebraMap ℂ H) =
        ∑ d ∈ hf.toFinset, (c d m1).map (algebraMap ℂ H) := by
      rw [hseq]
      show Polynomial.map (algebraMap ℂ H) (∑ᶠ d ∈ {d | coord d = l1}, c d m1) = _
      rw [finsum_mem_eq_sum _ hf, Polynomial.map_sum]
    have hsuppif : Function.HasFiniteSupport
        (fun d => if coord d = l1 then (c d m1).map (algebraMap ℂ H) else 0) := by
      apply Set.Finite.subset hfib
      intro d hd
      rw [Function.mem_support] at hd
      by_cases hdcoord : coord d = l1
      · rw [if_pos hdcoord] at hd
        refine ⟨hdcoord, ?_⟩
        intro hc0
        rw [hc0] at hd
        simp at hd
      · rw [if_neg hdcoord] at hd
        exact absurd rfl hd
    rw [hfinset, finsum_eq_sum _ hsuppif]
    trans (∑ d ∈ hf.toFinset,
      (if coord d = l1 then (c d m1).map (algebraMap ℂ H) else 0))
    · apply Finset.sum_congr rfl
      intro d hd
      have hdcoord : coord d = l1 := ((Set.Finite.mem_toFinset hf).mp hd).1
      rw [if_pos hdcoord]
    · symm
      apply Finset.sum_subset
      · intro d hd
        have hd' : (if coord d = l1 then (c d m1).map (algebraMap ℂ H) else 0) ≠ 0 :=
          Function.mem_support.mp ((Set.Finite.mem_toFinset hsuppif).mp hd)
        by_cases hdcoord : coord d = l1
        · rw [if_pos hdcoord] at hd'
          apply (Set.Finite.mem_toFinset hf).mpr
          refine ⟨hdcoord, Function.mem_support.mpr ?_⟩
          intro hc0
          rw [hc0] at hd'
          simp at hd'
        · rw [if_neg hdcoord] at hd'
          exact absurd rfl hd'
      · intro d _ hd
        have hd' : d ∉ Function.support
            (fun d => if coord d = l1 then (c d m1).map (algebraMap ℂ H) else 0) :=
          fun h => hd ((Set.Finite.mem_toFinset hsuppif).mpr h)
        exact of_not_not (fun hne => hd' (Function.mem_support.mpr hne))
  have hpolymul : ∀ (d : D) (m1 : J →₀ ℕ) (Y : Polynomial H),
      (c d m1).map (algebraMap ℂ H) * Y =
        ∑ᶠ z, ((c d m1).coeff z) • ((Polynomial.X : Polynomial H) ^ z * Y) := by
    intro d m1 Y
    have hfin_exp : Function.HasFiniteSupport
        (fun z => Polynomial.C (algebraMap ℂ H ((c d m1).coeff z)) *
          (Polynomial.X : Polynomial H) ^ z) := by
      apply Set.Finite.subset (Finset.finite_toSet (c d m1).support)
      intro z hz
      rw [Function.mem_support] at hz
      rw [Finset.mem_coe, Polynomial.mem_support_iff]
      intro h0
      apply hz
      simp [h0]
    have hexp : (c d m1).map (algebraMap ℂ H) =
        ∑ᶠ z, Polynomial.C (algebraMap ℂ H ((c d m1).coeff z)) *
          (Polynomial.X : Polynomial H) ^ z := by
      calc (c d m1).map (algebraMap ℂ H)
          = ∑ z ∈ ((c d m1).map (algebraMap ℂ H)).support,
              Polynomial.C (algebraMap ℂ H ((c d m1).coeff z)) *
                (Polynomial.X : Polynomial H) ^ z := by
            conv_lhs => rw [← Polynomial.sum_C_mul_X_pow_eq ((c d m1).map (algebraMap ℂ H))]
            show (∑ z ∈ ((c d m1).map (algebraMap ℂ H)).support,
                Polynomial.C (((c d m1).map (algebraMap ℂ H)).coeff z) *
                  (Polynomial.X : Polynomial H) ^ z) = _
            apply Finset.sum_congr rfl
            intro z _
            rw [Polynomial.coeff_map]
        _ = ∑ z ∈ hfin_exp.toFinset,
              Polynomial.C (algebraMap ℂ H ((c d m1).coeff z)) *
                (Polynomial.X : Polynomial H) ^ z := by
            apply Finset.sum_subset
            · intro z hz
              rw [Polynomial.mem_support_iff] at hz
              apply (Set.Finite.mem_toFinset hfin_exp).mpr
              rw [Polynomial.coeff_map] at hz
              rw [Function.mem_support]
              intro hzero
              apply hz
              have hcoeff := congrArg (fun p : Polynomial H => p.coeff z) hzero
              simp only [Polynomial.coeff_C_mul_X_pow, if_pos rfl, Polynomial.coeff_zero] at hcoeff
              exact hcoeff
            · intro z _ hz
              have h0 : ((c d m1).map (algebraMap ℂ H)).coeff z = 0 :=
                of_not_not (fun hc => hz (Polynomial.mem_support_iff.mpr hc))
              rw [Polynomial.coeff_map] at h0
              simp [h0]
        _ = ∑ᶠ z, Polynomial.C (algebraMap ℂ H ((c d m1).coeff z)) *
              (Polynomial.X : Polynomial H) ^ z := (finsum_eq_sum _ hfin_exp).symm
    rw [hexp, finsum_mul' _ Y hfin_exp]
    apply finsum_congr
    intro z
    rw [mul_assoc, hCsmul]
  intro l m
  dsimp only
  refine ⟨?_, ?_⟩
  · apply Set.Finite.subset (hfin_t l m)
    intro t ht
    rw [Function.mem_support] at ht
    by_cases hcond : t.1.1 + t.2.1 = l ∧ t.1.2 + t.2.2 = m ∧ ∀ j, Odd (bulk j) → m j ≤ 1
    · rw [if_pos hcond] at ht
      obtain ⟨h1, h2, h3⟩ := hcond
      refine ⟨h1, h2, ?_, ?_⟩
      · have hscalarne : scalar t.1.1 t.1.2 ≠ 0 := by
          intro hs0
          rw [hs0] at ht
          simp at ht
        by_contra hcon
        push_neg at hcon
        exact hscalarne (fourierCoefficientReindex_eq_zero hscalar t.1.1 t.1.2 hcon)
      · have hvalne : FourierConvolutionValue bulk coord f
            (fun d m => if d = 0 ∧ m = 0 then Finsupp.mapDomain (fun a => (a, 0)) r else 0)
            t.2.1 t.2.2 ≠ 0 := by
          intro hv
          rw [hv] at ht
          simp at ht
        rw [hconst] at hvalne
        by_cases hb2 : ∃ j, Odd (bulk j) ∧ 1 < t.2.2 j
        · rw [if_pos hb2] at hvalne
          exact absurd rfl hvalne
        · rw [if_neg hb2] at hvalne
          by_contra hcon
          push_neg at hcon
          exact hvalne (finsum_eq_zero_of_forall_eq_zero hcon)
    · rw [if_neg hcond] at ht
      exact absurd rfl ht
  · by_cases hbadm : ∃ j, Odd (bulk j) ∧ 1 < m j
    · rw [fourierConvolutionValue_def, if_pos hbadm]
      symm
      apply finsum_eq_zero_of_forall_eq_zero
      intro t
      have hcondfalse : ¬ (t.1.1 + t.2.1 = l ∧ t.1.2 + t.2.2 = m ∧
          ∀ j, Odd (bulk j) → m j ≤ 1) := by
        rintro ⟨-, -, h3⟩
        obtain ⟨j, hj1, hj2⟩ := hbadm
        exact not_le.mpr hj2 (h3 j hj1)
      exact if_neg hcondfalse
    · have hterm_expand : ∀ t : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)),
          (if t.1.1 + t.2.1 = l ∧ t.1.2 + t.2.2 = m ∧ ∀ j, Odd (bulk j) → m j ≤ 1 then
            (bulkKoszulSign bulk (t.1.2.toMultiset.sort (fun a b : J => a ≤ b) ++
                t.2.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
              (Polynomial.map (algebraMap ℂ H) (scalar t.1.1 t.1.2) *
                FourierConvolutionValue bulk coord f
                  (fun d m => if d = 0 ∧ m = 0 then
                    Finsupp.mapDomain (fun a => (a, 0)) r else 0) t.2.1 t.2.2)
          else 0) =
          ∑ᶠ x : D × (((I × ℕ) × ℕ) × ℕ),
            (if t.1.1 + t.2.1 = l ∧ t.1.2 + t.2.2 = m ∧ ∀ j, Odd (bulk j) → m j ≤ 1 then
              (bulkKoszulSign bulk (t.1.2.toMultiset.sort (fun a b : J => a ≤ b) ++
                  t.2.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
                (if coord x.1 = t.1.1 then
                  ((c x.1 t.1.2).coeff x.2.2) •
                    ((Polynomial.X : Polynomial H) ^ x.2.2 *
                      ((if x.2.1.1.2 = 0 then r x.2.1.1.1 else 0).coeff x.2.1.2) •
                        ((Polynomial.X : Polynomial H) ^ x.2.1.1.2 *
                          f (x.2.1.1.1, x.2.1.2) t.2.1 t.2.2))
                else 0)
            else 0) := by
        intro t
        by_cases hcondt : t.1.1 + t.2.1 = l ∧ t.1.2 + t.2.2 = m ∧
            ∀ j, Odd (bulk j) → m j ≤ 1
        · have hnotbad2 : ¬ ∃ j, Odd (bulk j) ∧ 1 < t.2.2 j := by
            rintro ⟨j, hj1, hj2⟩
            apply hbadm
            refine ⟨j, hj1, ?_⟩
            have hmj : t.1.2 j + t.2.2 j = m j := by
              have h := congrArg (fun u : J →₀ ℕ => u j) hcondt.2.1
              simpa [Finsupp.add_apply] using h
            omega
          have hfib_t := (hscalar t.1.1 t.1.2).1
          have hAfin : Function.HasFiniteSupport
              (fun d => if coord d = t.1.1 then (c d t.1.2).map (algebraMap ℂ H) else 0) := by
            apply Set.Finite.subset hfib_t
            intro d hd
            rw [Function.mem_support] at hd
            by_cases hdcoord : coord d = t.1.1
            · rw [if_pos hdcoord] at hd
              refine ⟨hdcoord, ?_⟩
              intro hc0
              rw [hc0] at hd
              simp at hd
            · rw [if_neg hdcoord] at hd
              exact absurd rfl hd
          have hBfin := hfin_qconst t.2.1 t.2.2
          have hsupp_qz : ∀ d, Function.HasFiniteSupport
              (fun p : ((I × ℕ) × ℕ) × ℕ =>
                if coord d = t.1.1 then
                  ((c d t.1.2).coeff p.2) •
                    ((Polynomial.X : Polynomial H) ^ p.2 *
                      (((if p.1.1.2 = 0 then r p.1.1.1 else 0).coeff p.1.2) •
                        ((Polynomial.X : Polynomial H) ^ p.1.1.2 *
                          f (p.1.1.1, p.1.2) t.2.1 t.2.2)))
                else 0) := by
            intro d
            apply Set.Finite.subset
              (hfinprod _ _ hBfin (Finset.finite_toSet (c d t.1.2).support))
            rintro ⟨q, z⟩ hq
            rw [Function.mem_support] at hq
            by_cases hdcoord : coord d = t.1.1
            · rw [if_pos hdcoord] at hq
              have hcoeff : ((c d t.1.2).coeff z) ≠ 0 := by
                intro h0
                rw [h0] at hq
                simp at hq
              have hB : ((if q.1.2 = 0 then r q.1.1 else 0).coeff q.2) •
                  ((Polynomial.X : Polynomial H) ^ q.1.2 *
                    f (q.1.1, q.2) t.2.1 t.2.2) ≠ 0 := by
                intro h0
                rw [h0] at hq
                simp at hq
              exact Set.mk_mem_prod (Function.mem_support.mpr hB)
                (Finset.mem_coe.mpr (Polynomial.mem_support_iff.mpr hcoeff))
            · rw [if_neg hdcoord] at hq
              exact absurd rfl hq
          have hsuppF1t : Function.HasFiniteSupport
              (fun x : D × (((I × ℕ) × ℕ) × ℕ) =>
                if coord x.1 = t.1.1 then
                  ((c x.1 t.1.2).coeff x.2.2) •
                    ((Polynomial.X : Polynomial H) ^ x.2.2 *
                      (((if x.2.1.1.2 = 0 then r x.2.1.1.1 else 0).coeff x.2.1.2) •
                        ((Polynomial.X : Polynomial H) ^ x.2.1.1.2 *
                          f (x.2.1.1.1, x.2.1.2) t.2.1 t.2.2)))
                else 0) := by
            apply Set.Finite.subset (hfinprod _ _ hfib_t (hfinprod _ _ hBfin
              (Set.Finite.biUnion hfib_t
                (fun d _ => Finset.finite_toSet (c d t.1.2).support))))
            rintro ⟨d, q, z⟩ hx
            rw [Function.mem_support] at hx
            by_cases hdcoord : coord d = t.1.1
            · rw [if_pos hdcoord] at hx
              have hcoeff : ((c d t.1.2).coeff z) ≠ 0 := by
                intro h0
                rw [h0] at hx
                simp at hx
              have hB : ((if q.1.2 = 0 then r q.1.1 else 0).coeff q.2) •
                  ((Polynomial.X : Polynomial H) ^ q.1.2 *
                    f (q.1.1, q.2) t.2.1 t.2.2) ≠ 0 := by
                intro h0
                rw [h0] at hx
                simp at hx
              have hcne : c d t.1.2 ≠ 0 := by
                intro h0
                rw [h0] at hcoeff
                simp at hcoeff
              exact Set.mk_mem_prod ⟨hdcoord, hcne⟩
                (Set.mk_mem_prod (Function.mem_support.mpr hB)
                  (Set.mem_biUnion ⟨hdcoord, hcne⟩
                    (Finset.mem_coe.mpr (Polynomial.mem_support_iff.mpr hcoeff))))
            · rw [if_neg hdcoord] at hx
              exact absurd rfl hx
          have hsuppDq : Function.HasFiniteSupport
              (fun p : D × ((I × ℕ) × ℕ) =>
                ∑ᶠ z, (if coord p.1 = t.1.1 then
                  ((c p.1 t.1.2).coeff z) •
                    ((Polynomial.X : Polynomial H) ^ z *
                      (((if p.2.1.2 = 0 then r p.2.1.1 else 0).coeff p.2.2) •
                        ((Polynomial.X : Polynomial H) ^ p.2.1.2 *
                          f (p.2.1.1, p.2.2) t.2.1 t.2.2)))
                else 0)) := by
            apply Set.Finite.subset (hfinprod _ _ hfib_t hBfin)
            rintro ⟨d, q⟩ hx
            rw [Function.mem_support] at hx
            have hexz : ∃ z, (if coord d = t.1.1 then
                ((c d t.1.2).coeff z) •
                  ((Polynomial.X : Polynomial H) ^ z *
                    (((if q.1.2 = 0 then r q.1.1 else 0).coeff q.2) •
                      ((Polynomial.X : Polynomial H) ^ q.1.2 *
                        f (q.1.1, q.2) t.2.1 t.2.2)))
              else 0) ≠ 0 := by
              by_contra hall
              push_neg at hall
              exact hx (finsum_eq_zero_of_forall_eq_zero hall)
            obtain ⟨z, hz⟩ := hexz
            by_cases hdcoord : coord d = t.1.1
            · rw [if_pos hdcoord] at hz
              have hcoeff : ((c d t.1.2).coeff z) ≠ 0 := by
                intro h0
                rw [h0] at hz
                simp at hz
              have hB : ((if q.1.2 = 0 then r q.1.1 else 0).coeff q.2) •
                  ((Polynomial.X : Polynomial H) ^ q.1.2 *
                    f (q.1.1, q.2) t.2.1 t.2.2) ≠ 0 := by
                intro h0
                rw [h0] at hz
                simp at hz
              have hcne : c d t.1.2 ≠ 0 := by
                intro h0
                rw [h0] at hcoeff
                simp at hcoeff
              exact Set.mk_mem_prod ⟨hdcoord, hcne⟩ (Function.mem_support.mpr hB)
            · rw [if_neg hdcoord] at hz
              exact absurd rfl hz
          rw [if_pos hcondt]
          have hRHS : (∑ᶠ x : D × (((I × ℕ) × ℕ) × ℕ),
                (if t.1.1 + t.2.1 = l ∧ t.1.2 + t.2.2 = m ∧
                    ∀ j, Odd (bulk j) → m j ≤ 1 then
                  (bulkKoszulSign bulk (t.1.2.toMultiset.sort (fun a b : J => a ≤ b) ++
                      t.2.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
                    (if coord x.1 = t.1.1 then
                      ((c x.1 t.1.2).coeff x.2.2) •
                        ((Polynomial.X : Polynomial H) ^ x.2.2 *
                          (((if x.2.1.1.2 = 0 then r x.2.1.1.1 else 0).coeff x.2.1.2) •
                            ((Polynomial.X : Polynomial H) ^ x.2.1.1.2 *
                              f (x.2.1.1.1, x.2.1.2) t.2.1 t.2.2)))
                    else 0)
                else 0)) =
              (bulkKoszulSign bulk (t.1.2.toMultiset.sort (fun a b : J => a ≤ b) ++
                  t.2.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
                (∑ᶠ x : D × (((I × ℕ) × ℕ) × ℕ),
                  (if coord x.1 = t.1.1 then
                    ((c x.1 t.1.2).coeff x.2.2) •
                      ((Polynomial.X : Polynomial H) ^ x.2.2 *
                        (((if x.2.1.1.2 = 0 then r x.2.1.1.1 else 0).coeff x.2.1.2) •
                          ((Polynomial.X : Polynomial H) ^ x.2.1.1.2 *
                            f (x.2.1.1.1, x.2.1.2) t.2.1 t.2.2)))
                  else 0)) := by
            rw [smul_finsum' _ hsuppF1t]
            apply finsum_congr
            intro x
            rw [if_pos hcondt]
          rw [hRHS]
          congr 1
          calc (scalar t.1.1 t.1.2).map (algebraMap ℂ H) *
                FourierConvolutionValue bulk coord f
                  (fun d m => if d = 0 ∧ m = 0 then
                    Finsupp.mapDomain (fun a => (a, 0)) r else 0) t.2.1 t.2.2
              = (∑ᶠ d, (if coord d = t.1.1 then
                    (c d t.1.2).map (algebraMap ℂ H) else 0)) *
                  (∑ᶠ q : (I × ℕ) × ℕ,
                    ((if q.1.2 = 0 then r q.1.1 else 0).coeff q.2) •
                      ((Polynomial.X : Polynomial H) ^ q.1.2 *
                        f (q.1.1, q.2) t.2.1 t.2.2)) := by
                rw [hscal, hconst, if_neg hnotbad2]
            _ = ∑ᶠ p : D × ((I × ℕ) × ℕ),
                  (if coord p.1 = t.1.1 then
                    (c p.1 t.1.2).map (algebraMap ℂ H) else 0) *
                    (((if p.2.1.2 = 0 then r p.2.1.1 else 0).coeff p.2.2) •
                      ((Polynomial.X : Polynomial H) ^ p.2.1.2 *
                        f (p.2.1.1, p.2.2) t.2.1 t.2.2)) :=
                finsum_mul_finsum_of_hasFiniteSupport _ _ hAfin hBfin
            _ = ∑ᶠ p : D × ((I × ℕ) × ℕ),
                  ∑ᶠ z, (if coord p.1 = t.1.1 then
                    ((c p.1 t.1.2).coeff z) •
                      ((Polynomial.X : Polynomial H) ^ z *
                        (((if p.2.1.2 = 0 then r p.2.1.1 else 0).coeff p.2.2) •
                          ((Polynomial.X : Polynomial H) ^ p.2.1.2 *
                            f (p.2.1.1, p.2.2) t.2.1 t.2.2)))
                  else 0) := by
                apply finsum_congr
                rintro ⟨d, q⟩
                by_cases hd : coord d = t.1.1
                · calc (if coord d = t.1.1 then
                        (c d t.1.2).map (algebraMap ℂ H) else 0) *
                        (((if q.1.2 = 0 then r q.1.1 else 0).coeff q.2) •
                          ((Polynomial.X : Polynomial H) ^ q.1.2 *
                            f (q.1.1, q.2) t.2.1 t.2.2))
                      = (c d t.1.2).map (algebraMap ℂ H) *
                          (((if q.1.2 = 0 then r q.1.1 else 0).coeff q.2) •
                            ((Polynomial.X : Polynomial H) ^ q.1.2 *
                              f (q.1.1, q.2) t.2.1 t.2.2)) := by
                        rw [if_pos hd]
                    _ = ∑ᶠ z, ((c d t.1.2).coeff z) •
                          ((Polynomial.X : Polynomial H) ^ z *
                            (((if q.1.2 = 0 then r q.1.1 else 0).coeff q.2) •
                              ((Polynomial.X : Polynomial H) ^ q.1.2 *
                                f (q.1.1, q.2) t.2.1 t.2.2))) :=
                        hpolymul d t.1.2 _
                    _ = ∑ᶠ z, (if coord d = t.1.1 then
                          ((c d t.1.2).coeff z) •
                            ((Polynomial.X : Polynomial H) ^ z *
                              (((if q.1.2 = 0 then r q.1.1 else 0).coeff q.2) •
                                ((Polynomial.X : Polynomial H) ^ q.1.2 *
                                  f (q.1.1, q.2) t.2.1 t.2.2)))
                        else 0) :=
                        finsum_congr (fun z => by rw [if_pos hd])
                · rw [if_neg hd, zero_mul]
                  symm
                  apply finsum_eq_zero_of_forall_eq_zero
                  intro z
                  rw [if_neg hd]
            _ = ∑ᶠ d, ∑ᶠ q : (I × ℕ) × ℕ,
                  ∑ᶠ z, (if coord d = t.1.1 then
                    ((c d t.1.2).coeff z) •
                      ((Polynomial.X : Polynomial H) ^ z *
                        (((if q.1.2 = 0 then r q.1.1 else 0).coeff q.2) •
                          ((Polynomial.X : Polynomial H) ^ q.1.2 *
                            f (q.1.1, q.2) t.2.1 t.2.2)))
                  else 0) :=
                (finsum_prod_of_hasFiniteSupport _ hsuppDq).symm
            _ = ∑ᶠ d, ∑ᶠ p : ((I × ℕ) × ℕ) × ℕ,
                  (if coord d = t.1.1 then
                    ((c d t.1.2).coeff p.2) •
                      ((Polynomial.X : Polynomial H) ^ p.2 *
                        (((if p.1.1.2 = 0 then r p.1.1.1 else 0).coeff p.1.2) •
                          ((Polynomial.X : Polynomial H) ^ p.1.1.2 *
                            f (p.1.1.1, p.1.2) t.2.1 t.2.2)))
                  else 0) :=
                finsum_congr (fun d => finsum_prod_of_hasFiniteSupport _ (hsupp_qz d))
            _ = ∑ᶠ x : D × (((I × ℕ) × ℕ) × ℕ),
                  (if coord x.1 = t.1.1 then
                    ((c x.1 t.1.2).coeff x.2.2) •
                      ((Polynomial.X : Polynomial H) ^ x.2.2 *
                        (((if x.2.1.1.2 = 0 then r x.2.1.1.1 else 0).coeff x.2.1.2) •
                          ((Polynomial.X : Polynomial H) ^ x.2.1.1.2 *
                            f (x.2.1.1.1, x.2.1.2) t.2.1 t.2.2)))
                  else 0) :=
                finsum_prod_of_hasFiniteSupport _ hsuppF1t
        · rw [if_neg hcondt]
          symm
          apply finsum_eq_zero_of_forall_eq_zero
          intro x
          rw [if_neg hcondt]
      have hg_inj : Function.Injective
          (fun y : (D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m}) × ((I × ℕ) × ℕ) =>
            (((coord y.1.1, y.1.2.1.1), (l - coord y.1.1, y.1.2.1.2)),
              (y.1.1, ((y.2.1.1, 0), y.2.2), y.2.1.2))) := by
        intro y1 y2 h
        have hd : y1.1.1 = y2.1.1 :=
          congrArg (fun x : ((L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) ×
            (D × (((I × ℕ) × ℕ) × ℕ)) => x.2.1) h
        have hm1 : y1.1.2.1.1 = y2.1.2.1.1 :=
          congrArg (fun x : ((L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) ×
            (D × (((I × ℕ) × ℕ) × ℕ)) => x.1.1.2) h
        have hm2 : y1.1.2.1.2 = y2.1.2.1.2 :=
          congrArg (fun x : ((L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) ×
            (D × (((I × ℕ) × ℕ) × ℕ)) => x.1.2.2) h
        have ha : y1.2.1.1 = y2.2.1.1 :=
          congrArg (fun x : ((L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) ×
            (D × (((I × ℕ) × ℕ) × ℕ)) => x.2.2.1.1.1) h
        have hk : y1.2.2 = y2.2.2 :=
          congrArg (fun x : ((L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) ×
            (D × (((I × ℕ) × ℕ) × ℕ)) => x.2.2.1.2) h
        have hz : y1.2.1.2 = y2.2.1.2 :=
          congrArg (fun x : ((L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) ×
            (D × (((I × ℕ) × ℕ) × ℕ)) => x.2.2.2) h
        exact Prod.ext (Prod.ext hd (Subtype.ext (Prod.ext hm1 hm2)))
          (Prod.ext (Prod.ext ha hz) hk)
      have hzero_out : ∀ x : ((L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) ×
            (D × (((I × ℕ) × ℕ) × ℕ)),
          x ∉ Set.range (fun y : (D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m}) ×
              ((I × ℕ) × ℕ) =>
            (((coord y.1.1, y.1.2.1.1), (l - coord y.1.1, y.1.2.1.2)),
              (y.1.1, ((y.2.1.1, 0), y.2.2), y.2.1.2))) →
          (if x.1.1.1 + x.1.2.1 = l ∧ x.1.1.2 + x.1.2.2 = m ∧
              ∀ j, Odd (bulk j) → m j ≤ 1 then
            (bulkKoszulSign bulk (x.1.1.2.toMultiset.sort (fun a b : J => a ≤ b) ++
                x.1.2.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
              (if coord x.2.1 = x.1.1.1 then
                ((c x.2.1 x.1.1.2).coeff x.2.2.2) •
                  ((Polynomial.X : Polynomial H) ^ x.2.2.2 *
                    ((if x.2.2.1.1.2 = 0 then r x.2.2.1.1.1 else 0).coeff x.2.2.1.2) •
                      ((Polynomial.X : Polynomial H) ^ x.2.2.1.1.2 *
                        f (x.2.2.1.1.1, x.2.2.1.2) x.1.2.1 x.1.2.2))
              else 0)
          else 0) = 0 := by
        rintro ⟨⟨⟨l1, m1⟩, ⟨l2, m2⟩⟩, ⟨d, ⟨⟨a, n⟩, k⟩, z⟩⟩ hx
        by_contra hne
        apply hx
        have hcond : l1 + l2 = l ∧ m1 + m2 = m ∧ ∀ j, Odd (bulk j) → m j ≤ 1 := by
          by_contra hc
          apply hne
          rw [if_neg hc]
        have hcoord : coord d = l1 := by
          by_contra hc
          apply hne
          rw [if_pos hcond, if_neg hc, smul_zero]
        have hn : n = 0 := by
          by_contra hc
          apply hne
          rw [if_pos hcond, if_pos hcoord]
          simp [hc]
        refine ⟨((d, ⟨(m1, m2), hcond.2.1⟩), ((a, z), k)), ?_⟩
        subst hn
        dsimp only
        refine Prod.ext (Prod.ext (Prod.ext hcoord rfl) (Prod.ext ?_ rfl))
          (Prod.ext rfl (Prod.ext (Prod.ext rfl rfl) rfl))
        rw [hcoord, ← hcond.1, add_sub_cancel_left]
      have hterm_eq : ∀ y : (D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m}) ×
            ((I × ℕ) × ℕ),
          (if (coord y.1.1) + (l - coord y.1.1) = l ∧
              y.1.2.1.1 + y.1.2.1.2 = m ∧ ∀ j, Odd (bulk j) → m j ≤ 1 then
            (bulkKoszulSign bulk (y.1.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
                y.1.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
              (if coord y.1.1 = coord y.1.1 then
                ((c y.1.1 y.1.2.1.1).coeff y.2.1.2) •
                  ((Polynomial.X : Polynomial H) ^ y.2.1.2 *
                    ((if ((y.2.1.1, 0), y.2.2).1.2 = 0 then r ((y.2.1.1, 0), y.2.2).1.1
                      else 0).coeff ((y.2.1.1, 0), y.2.2).2) •
                      ((Polynomial.X : Polynomial H) ^ ((y.2.1.1, 0), y.2.2).1.2 *
                        f ((((y.2.1.1, 0), y.2.2).1.1), ((y.2.1.1, 0), y.2.2).2)
                          (l - coord y.1.1) y.1.2.1.2))
              else 0)
          else 0) =
          (bulkKoszulSign bulk (y.1.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
              y.1.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
            (((pc y.1.1 y.1.2.1.1 y.2.1).coeff y.2.2) •
              ((Polynomial.X : Polynomial H) ^ y.2.1.2 *
                f (y.2.1.1, y.2.2) (l - coord y.1.1) y.1.2.1.2)) := by
        rintro ⟨⟨d, ⟨⟨m1, m2⟩, hm⟩⟩, ⟨⟨a, z⟩, k⟩⟩
        have hcond : coord d + (l - coord d) = l ∧ m1 + m2 = m ∧
            ∀ j, Odd (bulk j) → m j ≤ 1 := by
          refine ⟨by rw [add_comm, sub_add_cancel], hm, ?_⟩
          intro j hj
          by_contra hgt
          exact hbadm ⟨j, hj, not_le.mp hgt⟩
        rw [if_pos hcond, if_pos rfl]
        dsimp only
        rw [if_pos rfl]
        simp only [pow_zero, one_mul, hpc]
        simp [smul_smul, mul_smul_comm]
      have hsuppF2 : Function.HasFiniteSupport
          (fun p : ((L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) × (D × (((I × ℕ) × ℕ) × ℕ)) =>
            if p.1.1.1 + p.1.2.1 = l ∧ p.1.1.2 + p.1.2.2 = m ∧
                ∀ j, Odd (bulk j) → m j ≤ 1 then
              (bulkKoszulSign bulk (p.1.1.2.toMultiset.sort (fun a b : J => a ≤ b) ++
                  p.1.2.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
                (if coord p.2.1 = p.1.1.1 then
                  ((c p.2.1 p.1.1.2).coeff p.2.2.2) •
                    ((Polynomial.X : Polynomial H) ^ p.2.2.2 *
                      ((if p.2.2.1.1.2 = 0 then r p.2.2.1.1.1 else 0).coeff p.2.2.1.2) •
                        ((Polynomial.X : Polynomial H) ^ p.2.2.1.1.2 *
                          f (p.2.2.1.1.1, p.2.2.1.2) p.1.2.1 p.1.2.2))
                else 0)
            else 0) := by
        have hTfin := hfin_t l m
        have hDset : (⋃ t ∈ {t : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) |
            t.1.1 + t.2.1 = l ∧ t.1.2 + t.2.2 = m ∧
            (∃ d, coord d = t.1.1 ∧ c d t.1.2 ≠ 0) ∧
            (∃ q : (I × ℕ) × ℕ, ((if q.1.2 = 0 then r q.1.1 else 0).coeff q.2) •
              ((Polynomial.X : Polynomial H) ^ q.1.2 * f (q.1.1, q.2) t.2.1 t.2.2) ≠ 0)},
            {d | coord d = t.1.1 ∧ c d t.1.2 ≠ 0}).Finite :=
          Set.Finite.biUnion hTfin (fun t _ => (hscalar t.1.1 t.1.2).1)
        have hQset : (⋃ t ∈ {t : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) |
            t.1.1 + t.2.1 = l ∧ t.1.2 + t.2.2 = m ∧
            (∃ d, coord d = t.1.1 ∧ c d t.1.2 ≠ 0) ∧
            (∃ q : (I × ℕ) × ℕ, ((if q.1.2 = 0 then r q.1.1 else 0).coeff q.2) •
              ((Polynomial.X : Polynomial H) ^ q.1.2 * f (q.1.1, q.2) t.2.1 t.2.2) ≠ 0)},
            Function.support (fun q : (I × ℕ) × ℕ =>
              ((if q.1.2 = 0 then r q.1.1 else 0).coeff q.2) •
                ((Polynomial.X : Polynomial H) ^ q.1.2 *
                  f (q.1.1, q.2) t.2.1 t.2.2))).Finite :=
          Set.Finite.biUnion hTfin (fun t _ => hfin_qconst t.2.1 t.2.2)
        have hZset : (⋃ p ∈ ({t : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) |
            t.1.1 + t.2.1 = l ∧ t.1.2 + t.2.2 = m ∧
            (∃ d, coord d = t.1.1 ∧ c d t.1.2 ≠ 0) ∧
            (∃ q : (I × ℕ) × ℕ, ((if q.1.2 = 0 then r q.1.1 else 0).coeff q.2) •
              ((Polynomial.X : Polynomial H) ^ q.1.2 * f (q.1.1, q.2) t.2.1 t.2.2) ≠ 0)} ×ˢ
            (⋃ t ∈ {t : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) |
            t.1.1 + t.2.1 = l ∧ t.1.2 + t.2.2 = m ∧
            (∃ d, coord d = t.1.1 ∧ c d t.1.2 ≠ 0) ∧
            (∃ q : (I × ℕ) × ℕ, ((if q.1.2 = 0 then r q.1.1 else 0).coeff q.2) •
              ((Polynomial.X : Polynomial H) ^ q.1.2 * f (q.1.1, q.2) t.2.1 t.2.2) ≠ 0)},
            {d | coord d = t.1.1 ∧ c d t.1.2 ≠ 0})),
            ((c p.2 p.1.1.2).support : Set ℕ)).Finite :=
          Set.Finite.biUnion (hfinprod _ _ hTfin hDset)
            (fun p _ => Finset.finite_toSet (c p.2 p.1.1.2).support)
        apply Set.Finite.subset (hfinprod _ _ hTfin (hfinprod _ _ hDset (hfinprod _ _ hQset hZset)))
        rintro ⟨⟨⟨l1, m1⟩, ⟨l2, m2⟩⟩, ⟨d, ⟨⟨a, n⟩, k⟩, z⟩⟩ hx
        rw [Function.mem_support] at hx
        have hcond : l1 + l2 = l ∧ m1 + m2 = m ∧ ∀ j, Odd (bulk j) → m j ≤ 1 := by
          by_contra hc
          rw [if_neg hc] at hx
          exact hx rfl
        have hcoord : coord d = l1 := by
          by_contra hc
          rw [if_pos hcond, if_neg hc, smul_zero] at hx
          exact hx rfl
        have hcoeff : ((c d m1).coeff z) ≠ 0 := by
          intro h0
          rw [if_pos hcond, if_pos hcoord, h0] at hx
          simp at hx
        have hcne : c d m1 ≠ 0 := by
          intro h0
          rw [h0] at hcoeff
          simp at hcoeff
        have hBne : ((if n = 0 then r a else 0).coeff k) •
            ((Polynomial.X : Polynomial H) ^ n * f (a, k) l2 m2) ≠ 0 := by
          intro h0
          rw [if_pos hcond, if_pos hcoord, h0] at hx
          simp at hx
        have htmem : ((l1, m1), (l2, m2)) ∈
            {t : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) |
            t.1.1 + t.2.1 = l ∧ t.1.2 + t.2.2 = m ∧
            (∃ d, coord d = t.1.1 ∧ c d t.1.2 ≠ 0) ∧
            (∃ q : (I × ℕ) × ℕ, ((if q.1.2 = 0 then r q.1.1 else 0).coeff q.2) •
              ((Polynomial.X : Polynomial H) ^ q.1.2 * f (q.1.1, q.2) t.2.1 t.2.2) ≠ 0)} :=
          ⟨hcond.1, hcond.2.1, ⟨d, hcoord, hcne⟩, ⟨((a, n), k), hBne⟩⟩
        have hdmem : d ∈ ⋃ t ∈ {t : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) |
            t.1.1 + t.2.1 = l ∧ t.1.2 + t.2.2 = m ∧
            (∃ d, coord d = t.1.1 ∧ c d t.1.2 ≠ 0) ∧
            (∃ q : (I × ℕ) × ℕ, ((if q.1.2 = 0 then r q.1.1 else 0).coeff q.2) •
              ((Polynomial.X : Polynomial H) ^ q.1.2 * f (q.1.1, q.2) t.2.1 t.2.2) ≠ 0)},
            {d | coord d = t.1.1 ∧ c d t.1.2 ≠ 0} :=
          Set.mem_biUnion htmem ⟨hcoord, hcne⟩
        have hqmem : ((a, n), k) ∈ ⋃ t ∈ {t : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) |
            t.1.1 + t.2.1 = l ∧ t.1.2 + t.2.2 = m ∧
            (∃ d, coord d = t.1.1 ∧ c d t.1.2 ≠ 0) ∧
            (∃ q : (I × ℕ) × ℕ, ((if q.1.2 = 0 then r q.1.1 else 0).coeff q.2) •
              ((Polynomial.X : Polynomial H) ^ q.1.2 * f (q.1.1, q.2) t.2.1 t.2.2) ≠ 0)},
            Function.support (fun q : (I × ℕ) × ℕ =>
              ((if q.1.2 = 0 then r q.1.1 else 0).coeff q.2) •
                ((Polynomial.X : Polynomial H) ^ q.1.2 *
                  f (q.1.1, q.2) t.2.1 t.2.2)) :=
          Set.mem_biUnion htmem (Function.mem_support.mpr hBne)
        have hzmem : z ∈ ⋃ p ∈ ({t : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) |
            t.1.1 + t.2.1 = l ∧ t.1.2 + t.2.2 = m ∧
            (∃ d, coord d = t.1.1 ∧ c d t.1.2 ≠ 0) ∧
            (∃ q : (I × ℕ) × ℕ, ((if q.1.2 = 0 then r q.1.1 else 0).coeff q.2) •
              ((Polynomial.X : Polynomial H) ^ q.1.2 * f (q.1.1, q.2) t.2.1 t.2.2) ≠ 0)} ×ˢ
            (⋃ t ∈ {t : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) |
            t.1.1 + t.2.1 = l ∧ t.1.2 + t.2.2 = m ∧
            (∃ d, coord d = t.1.1 ∧ c d t.1.2 ≠ 0) ∧
            (∃ q : (I × ℕ) × ℕ, ((if q.1.2 = 0 then r q.1.1 else 0).coeff q.2) •
              ((Polynomial.X : Polynomial H) ^ q.1.2 * f (q.1.1, q.2) t.2.1 t.2.2) ≠ 0)},
            {d | coord d = t.1.1 ∧ c d t.1.2 ≠ 0})),
            ((c p.2 p.1.1.2).support : Set ℕ) :=
          Set.mem_biUnion (Set.mk_mem_prod htmem hdmem)
            (Finset.mem_coe.mpr (Polynomial.mem_support_iff.mpr hcoeff))
        exact Set.mk_mem_prod htmem (Set.mk_mem_prod hdmem (Set.mk_mem_prod hqmem hzmem))
      have hsign_ne : ∀ {n : ℕ} (ℓ : Fin n → J), bulkKoszulSign bulk ℓ ≠ 0 := by
        intro n ℓ
        unfold bulkKoszulSign
        exact pow_ne_zero _ (by norm_num)
      have hfin_qpc : ∀ s : D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m},
          Function.HasFiniteSupport
            (fun q : (I × ℕ) × ℕ => ((pc s.1 s.2.1.1 q.1).coeff q.2) •
              ((Polynomial.X : Polynomial H) ^ q.1.2 *
                f (q.1.1, q.2) (l - coord s.1) s.2.1.2)) := by
        intro s
        apply Set.Finite.of_injOn (f := fun q : (I × ℕ) × ℕ => (s, q)) _ _ (hfin_sq l m)
        · intro q hq
          rw [Function.mem_support] at hq ⊢
          intro hz
          apply hq
          have hsq : bulkKoszulSign bulk
                (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
                  s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get *
              bulkKoszulSign bulk
                (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
                  s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get = 1 := by
            unfold bulkKoszulSign
            rw [← mul_pow]
            simp
          have hcalc : (bulkKoszulSign bulk
                (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
                  s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
              ((bulkKoszulSign bulk
                (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
                  s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
                (((pc s.1 s.2.1.1 q.1).coeff q.2) •
                  ((Polynomial.X : Polynomial H) ^ q.1.2 *
                    f (q.1.1, q.2) (l - coord s.1) s.2.1.2))) =
              (((pc s.1 s.2.1.1 q.1).coeff q.2) •
                ((Polynomial.X : Polynomial H) ^ q.1.2 *
                  f (q.1.1, q.2) (l - coord s.1) s.2.1.2)) := by
            rw [smul_smul, hsq, one_smul]
          rw [hz, smul_zero] at hcalc
          exact hcalc.symm
        · intro q1 _ q2 _ h
          exact (Prod.ext_iff.mp h).2
      calc FourierConvolutionValue bulk coord f pc l m
          = ∑ᶠ s : D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m},
              (bulkKoszulSign bulk (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
                  s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
                (∑ᶠ q : (I × ℕ) × ℕ, ((pc s.1 s.2.1.1 q.1).coeff q.2) •
                  ((Polynomial.X : Polynomial H) ^ q.1.2 *
                    f (q.1.1, q.2) (l - coord s.1) s.2.1.2)) := by
            rw [fourierConvolutionValue_def, if_neg hbadm]
        _ = ∑ᶠ s : D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m},
              ∑ᶠ q : (I × ℕ) × ℕ,
                (bulkKoszulSign bulk (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
                    s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
                  (((pc s.1 s.2.1.1 q.1).coeff q.2) •
                    ((Polynomial.X : Polynomial H) ^ q.1.2 *
                      f (q.1.1, q.2) (l - coord s.1) s.2.1.2)) :=
            finsum_congr (fun s => smul_finsum' _ (hfin_qpc s))
        _ = ∑ᶠ y : (D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m}) × ((I × ℕ) × ℕ),
              (bulkKoszulSign bulk (y.1.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
                  y.1.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
                (((pc y.1.1 y.1.2.1.1 y.2.1).coeff y.2.2) •
                  ((Polynomial.X : Polynomial H) ^ y.2.1.2 *
                    f (y.2.1.1, y.2.2) (l - coord y.1.1) y.1.2.1.2)) :=
            finsum_prod_of_hasFiniteSupport _ (hfin_sq l m)
        _ = ∑ᶠ y : (D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m}) × ((I × ℕ) × ℕ),
              (if (coord y.1.1) + (l - coord y.1.1) = l ∧
                  y.1.2.1.1 + y.1.2.1.2 = m ∧ ∀ j, Odd (bulk j) → m j ≤ 1 then
                (bulkKoszulSign bulk (y.1.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
                    y.1.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
                  (if coord y.1.1 = coord y.1.1 then
                    ((c y.1.1 y.1.2.1.1).coeff y.2.1.2) •
                      ((Polynomial.X : Polynomial H) ^ y.2.1.2 *
                        ((if ((y.2.1.1, 0), y.2.2).1.2 = 0 then r ((y.2.1.1, 0), y.2.2).1.1
                          else 0).coeff ((y.2.1.1, 0), y.2.2).2) •
                          ((Polynomial.X : Polynomial H) ^ ((y.2.1.1, 0), y.2.2).1.2 *
                            f ((((y.2.1.1, 0), y.2.2).1.1), ((y.2.1.1, 0), y.2.2).2)
                              (l - coord y.1.1) y.1.2.1.2))
                  else 0)
              else 0) :=
            finsum_congr (fun y => (hterm_eq y).symm)
        _ = ∑ᶠ p : ((L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) × (D × (((I × ℕ) × ℕ) × ℕ)),
              (if p.1.1.1 + p.1.2.1 = l ∧ p.1.1.2 + p.1.2.2 = m ∧
                  ∀ j, Odd (bulk j) → m j ≤ 1 then
                (bulkKoszulSign bulk (p.1.1.2.toMultiset.sort (fun a b : J => a ≤ b) ++
                    p.1.2.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
                  (if coord p.2.1 = p.1.1.1 then
                    ((c p.2.1 p.1.1.2).coeff p.2.2.2) •
                      ((Polynomial.X : Polynomial H) ^ p.2.2.2 *
                        ((if p.2.2.1.1.2 = 0 then r p.2.2.1.1.1 else 0).coeff p.2.2.1.2) •
                          ((Polynomial.X : Polynomial H) ^ p.2.2.1.1.2 *
                            f (p.2.2.1.1.1, p.2.2.1.2) p.1.2.1 p.1.2.2))
                  else 0)
              else 0) :=
            TauCeti.finsum_comp_eq_of_injective hg_inj _ hzero_out
        _ = ∑ᶠ t : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)),
              ∑ᶠ x : D × (((I × ℕ) × ℕ) × ℕ),
                (if t.1.1 + t.2.1 = l ∧ t.1.2 + t.2.2 = m ∧ ∀ j, Odd (bulk j) → m j ≤ 1 then
                  (bulkKoszulSign bulk (t.1.2.toMultiset.sort (fun a b : J => a ≤ b) ++
                      t.2.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
                    (if coord x.1 = t.1.1 then
                      ((c x.1 t.1.2).coeff x.2.2) •
                        ((Polynomial.X : Polynomial H) ^ x.2.2 *
                          ((if x.2.1.1.2 = 0 then r x.2.1.1.1 else 0).coeff x.2.1.2) •
                            ((Polynomial.X : Polynomial H) ^ x.2.1.1.2 *
                              f (x.2.1.1.1, x.2.1.2) t.2.1 t.2.2))
                    else 0)
                else 0) :=
            (finsum_prod_of_hasFiniteSupport _ hsuppF2).symm
        _ = ∑ᶠ t : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)),
              (if t.1.1 + t.2.1 = l ∧ t.1.2 + t.2.2 = m ∧ ∀ j, Odd (bulk j) → m j ≤ 1 then
                (bulkKoszulSign bulk (t.1.2.toMultiset.sort (fun a b : J => a ≤ b) ++
                    t.2.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
                  (Polynomial.map (algebraMap ℂ H) (scalar t.1.1 t.1.2) *
                    FourierConvolutionValue bulk coord f
                      (fun d m => if d = 0 ∧ m = 0 then
                        Finsupp.mapDomain (fun a => (a, 0)) r else 0) t.2.1 t.2.2)
              else 0) :=
            finsum_congr (fun t => (hterm_expand t).symm)

end HodgeAtoms
