module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
import all HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
public import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.monotone.api
import Mathlib.Data.Multiset.Sort
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.order
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight
import all HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex

public section

namespace HodgeAtoms

/-- The Koszul sign of the sorted word of a bulk monomial, preceded by the empty word, is `1`. -/
@[blueprint "HodgeAtoms.bulkKoszulSign_sorted_aux"]
theorem bulkKoszulSign_sorted_aux {J : Type} [LinearOrder J] (bulk : J → ℤ) (m : J →₀ ℕ)
    (word : List J) (hword : word = (0 : J →₀ ℕ).toMultiset.sort ++ m.toMultiset.sort) :
    bulkKoszulSign bulk word.get = 1 := by
  have hs : word = m.toMultiset.sort := by
    rw [hword, map_zero, Multiset.sort_zero, List.nil_append]
  refine bulkKoszulSign_of_monotone bulk _ (List.pairwise_iff_get.mp ?_)
  rw [hs]
  exact Multiset.pairwise_sort _ _

/-- The chamber scalar action vanishes outside a target monoid, when the scalar
is supported in a first monoid, the input in a second, and the two monoids add
into the target. -/
@[blueprint "HodgeAtoms.fourierChamberScalarAction_apply_eq_zero_of_supports"]
theorem fourierChamberScalarAction_apply_eq_zero_of_supports
    {L J H : Type} [AddCommGroup L] [LinearOrder J] [Ring H] [Algebra ℂ H]
    {S1 S2 S : AddSubmonoid L} {theta : J → ℤ}
    (hS : ∀ x1 ∈ S1, ∀ x2 ∈ S2, x1 + x2 ∈ S)
    {s : L → (J →₀ ℕ) → Polynomial ℂ} {a v : L → (J →₀ ℕ) → Polynomial H}
    (hs : ∀ x m, x ∉ S1 → s x m = 0) (ha : ∀ x m, x ∉ S2 → a x m = 0)
    (hact : FourierChamberScalarAction theta s a v)
    {l : L} (hl : l ∉ S) (m : J →₀ ℕ) : v l m = 0 := by
  have h2 := (hact l m).2
  dsimp only at h2
  rw [h2]
  apply finsum_eq_zero_of_forall_eq_zero
  rintro ⟨⟨x1, m1⟩, ⟨x2, m2⟩⟩
  dsimp only
  by_cases hcond : x1 + x2 = l ∧ m1 + m2 = m ∧ ∀ j, Odd (theta j) → m j ≤ 1
  · rw [if_pos hcond]
    by_cases hc1 : x1 ∈ S1
    · by_cases hc2 : x2 ∈ S2
      · exfalso
        apply hl
        have hmem : x1 + x2 ∈ S := hS x1 hc1 x2 hc2
        rwa [hcond.1] at hmem
      · rw [ha x2 m2 hc2]
        simp
    · rw [hs x1 m1 hc1]
      simp
  · rw [if_neg hcond]

/-- Shifting a chamber scalar series by a chamber exponent raises its weight by
the weight of the shift. -/
@[blueprint "HodgeAtoms.fourierChamberScalarWeight_reindex_add"]
theorem fourierChamberScalarWeight_reindex_add
    {L J : Type} [AddCommGroup L] [LinearOrder J] {C : AddSubmonoid L} {wt : L →+ ℤ}
    {theta : J → ℤ} {δ : L} (hδ : δ ∈ C) {u : ℤ}
    {c τ : L → (J →₀ ℕ) → Polynomial ℂ}
    (hτ : FourierCoefficientReindex (fun d => d + δ) c τ)
    (hc : FourierChamberScalarWeight (C : Set L) wt theta u c) :
    FourierChamberScalarWeight (C : Set L) wt theta (u + wt δ) τ := by
  refine ⟨fun l m hl => ?_, fun l m k hk => ?_⟩
  · apply fourierCoefficientReindex_eq_zero hτ l m
    intro d hd
    apply hc.1 d m
    rcases hl with hlC | hlodd
    · apply Or.inl
      intro hdC
      apply hlC
      have hdC' : d ∈ C := hdC
      have hmem : d + δ ∈ C := add_mem hdC' hδ
      rwa [hd] at hmem
    · exact Or.inr hlodd
  · have hτeq : τ l m = c (l - δ) m := by
      have h := fourierCoefficientReindex_apply_of_injective hτ (add_left_injective δ)
        (l - δ) m
      rwa [sub_add_cancel] at h
    rw [hτeq] at hk
    have hcc := hc.2 (l - δ) m k hk
    have hwtl : wt l = wt (l - δ) + wt δ := by
      rw [← map_add wt (l - δ) δ, sub_add_cancel]
    omega

/-- A finite sum of chamber scalar series of the same homogeneous weight has
that weight. -/
@[blueprint "HodgeAtoms.fourierChamberScalarWeight_sum"]
theorem fourierChamberScalarWeight_sum
    {L J ι : Type} [AddCommGroup L] [LinearOrder J] {C : AddSubmonoid L} {wt : L →+ ℤ}
    {theta : J → ℤ} {u : ℤ} (s : Finset ι) {c : ι → L → (J →₀ ℕ) → Polynomial ℂ}
    (hc : ∀ i, FourierChamberScalarWeight (C : Set L) wt theta u (c i)) :
    FourierChamberScalarWeight (C : Set L) wt theta u
      (fun l m => ∑ i ∈ s, c i l m) := by
  refine ⟨fun l m hl => Finset.sum_eq_zero fun i _ => (hc i).1 l m hl, fun l m k hk => ?_⟩
  have hcoeff : ∀ t : Finset ι, (∑ i ∈ t, c i l m).coeff k = ∑ i ∈ t, (c i l m).coeff k := by
    classical
    intro t
    induction t using Finset.induction with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
  dsimp only at hk
  rw [hcoeff] at hk
  obtain ⟨i, hi, hci⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  exact (hc i).2 l m k hci

/-- The output of the chamber scalar action of a homogeneous scalar supported in the chamber on
a chamber-supported input of weight `w` lies in the chamber piece of weight `u + w`, provided
the scalar is homogeneous of weight `u`, the lattice weight is additive, and the output vanishes
at nonzero second coordinate. -/
@[blueprint "fourier_chamber_scalar_action_mem_piece"]
theorem fourierChamberScalarAction_mem_piece
    {F L J : Type} [TopologicalSpace F] [AddCommGroup L] [LinearOrder J]
    {C : AddSubmonoid L} {weight : L × ℤ → ℤ} {theta : J → ℤ} {u w : ℤ}
    (hadd : ∀ x y : L × ℤ, weight (x + y) = weight x + weight y)
    {s : (L × ℤ) → (J →₀ ℕ) → Polynomial ℂ}
    {a v : (L × ℤ) → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F ℂ)}
    (hs : ∀ x m, x.2 ≠ 0 ∨ x.1 ∉ C → s x m = 0)
    (haS : ∀ x m, x.2 ≠ 0 ∨ x.1 ∉ C → a x m = 0)
    (hswt : ∀ x m k, (s x m).coeff k ≠ 0 →
      weight x + m.sum (fun j e => (e : ℤ) * theta j) + 2 * (k : ℤ) = u)
    (ha : a ∈ fourierTargetPositivePiece F L J (fun x => x.1 ∈ C ∧ x.2 = 0) weight theta w)
    (hact : FourierChamberScalarAction theta s a v)
    (hvsnd : ∀ (l : L) (k : ℤ) (m : J →₀ ℕ), k ≠ 0 → v (l, k) m = 0) :
    v ∈ fourierTargetPositivePiece F L J (fun x => x.1 ∈ C ∧ x.2 = 0) weight theta (u + w) := by
  rw [mem_fourierTargetPositivePiece_iff] at ha ⊢
  obtain ⟨ha1, ha2, hawt⟩ := ha
  refine ⟨?_, ?_, ?_⟩
  · intro l m hbad
    rcases hbad with hna | ⟨j, hjodd, hjm⟩
    · by_cases hk : l.2 = 0
      · obtain ⟨l1, rfl⟩ : ∃ l1, l = (l1, 0) := ⟨l.1, Prod.ext rfl hk⟩
        have hl1 : l1 ∉ C := fun h => hna ⟨h, rfl⟩
        exact fourierChamberScalarBasis_action_apply_eq_zero_of_not_mem hs haS hact hl1 m
      · obtain ⟨l1, k, rfl⟩ : ∃ l1 k, l = (l1, k) := ⟨l.1, l.2, Prod.ext rfl rfl⟩
        exact hvsnd l1 k m hk
    · have h2 := (hact l m).2
      dsimp only at h2
      rw [h2]
      apply finsum_eq_zero_of_forall_eq_zero
      rintro ⟨⟨x1, m1⟩, ⟨x2, m2⟩⟩
      dsimp only
      by_cases hcond : x1 + x2 = l ∧ m1 + m2 = m ∧ ∀ j, Odd (theta j) → m j ≤ 1
      · exfalso
        have hjle := hcond.2.2 j hjodd
        omega
      · rw [ite_eq_right hcond]
  · intro l m
    exact ⟨0, fun k hk => hvsnd l k m (ne_of_lt hk)⟩
  · intro l m k n hne
    classical
    have hpush : ∀ {ι : Type} (s : Finset ι)
        (G : ι → OrdinaryCohomologyRing F ℂ) (n : ℕ),
        (∑ x ∈ s, G x) n = ∑ x ∈ s, (G x) n := by
      intro ι s G n
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.add_apply, ih]
    have key : ∀ {ι : Type} (s : Finset ι) (G : ι → OrdinaryCohomologyRing F ℂ),
        (∑ x ∈ s, G x) n ≠ 0 → ∃ t ∈ s, (G t) n ≠ 0 := by
      intro ι s G hneG
      by_contra hcon
      push Not at hcon
      apply hneG
      rw [hpush]
      exact Finset.sum_eq_zero hcon
    have h2 := (hact l m).2
    dsimp only at h2
    rw [h2] at hne
    have hfin := (hact l m).1
    rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) ?_] at hne
    swap
    · intro t ht
      rw [Function.mem_support] at ht
      exact hfin.mem_toFinset.mpr ht
    rw [Polynomial.finsetSum_coeff] at hne
    obtain ⟨t, -, htne⟩ := key _ _ hne
    obtain ⟨⟨x1, m1⟩, ⟨x2, m2⟩⟩ := t
    dsimp only at htne
    by_cases hcond : x1 + x2 = l ∧ m1 + m2 = m ∧ ∀ j, Odd (theta j) → m j ≤ 1
    · rw [ite_eq_left hcond] at htne
      have hprod : (((s x1 m1).map (algebraMap ℂ (OrdinaryCohomologyRing F ℂ)) *
          a x2 m2).coeff k) n ≠ 0 := by
        intro hz
        apply htne
        rw [Polynomial.coeff_smul]
        change DFinsupp.evalAddMonoidHom n ((bulkKoszulSign theta
            ((m1.toMultiset.sort fun a b => a ≤ b) ++
              (m2.toMultiset.sort fun a b => a ≤ b)).get) •
          ((s x1 m1).map (algebraMap ℂ (OrdinaryCohomologyRing F ℂ)) * a x2 m2).coeff k) = 0
        rw [map_zsmul]
        have hz' : DFinsupp.evalAddMonoidHom n
            (((s x1 m1).map (algebraMap ℂ (OrdinaryCohomologyRing F ℂ)) * a x2 m2).coeff k) = 0 :=
          hz
        rw [hz', smul_zero]
      rw [Polynomial.coeff_mul] at hprod
      obtain ⟨⟨i, j⟩, hij, hneij⟩ := key _ _ hprod
      have hijk : i + j = k := Finset.mem_antidiagonal.mp hij
      rw [Polynomial.coeff_map] at hneij
      rw [DirectSum.mul_eq_sum_support_ghas_mul] at hneij
      obtain ⟨⟨p, q⟩, -, hnepq⟩ := key _ _ hneij
      have hpqn : p + q = n := by
        by_contra hc
        apply hnepq
        exact DirectSum.of_eq_of_ne _ _ _ (fun h => hc h.symm)
      rw [← hpqn, DirectSum.of_eq_same] at hnepq
      have hsne : (algebraMap ℂ (OrdinaryCohomologyRing F ℂ) ((s x1 m1).coeff i)) p ≠ 0 := by
        intro hz
        apply hnepq
        rw [hz]
        exact DirectSum.GNonUnitalNonAssocSemiring.zero_mul _
      have hane : ((a x2 m2).coeff j) q ≠ 0 := by
        intro hz
        apply hnepq
        rw [hz]
        exact DirectSum.GNonUnitalNonAssocSemiring.mul_zero _
      have hp0 : p = 0 := by
        by_contra hp
        apply hsne
        rw [Algebra.algebraMap_eq_smul_one, DFinsupp.smul_apply, DirectSum.one_def,
          DirectSum.of_eq_of_ne _ _ _ hp]
        simp
      have hscne : (s x1 m1).coeff i ≠ 0 := by
        intro hz
        apply hsne
        rw [hz]
        simp
      have hseq := hswt x1 m1 i hscne
      have haeq := hawt x2 m2 j q hane
      have hmsum : m.sum (fun j e => (e : ℤ) * theta j)
          = m1.sum (fun j e => (e : ℤ) * theta j) + m2.sum (fun j e => (e : ℤ) * theta j) := by
        rw [← hcond.2.1]
        exact Finsupp.sum_add_index' (fun a => by simp) (fun a b1 b2 => by push_cast; ring)
      have hwtl : weight l = weight x1 + weight x2 := by
        rw [← hcond.1]
        exact hadd x1 x2
      have hkZ : (i : ℤ) + (j : ℤ) = (k : ℤ) := by exact_mod_cast hijk
      have hnZ : (q : ℤ) = (n : ℤ) := by
        have hcast : ((p + q : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast hpqn
        rw [hp0] at hcast
        simpa using hcast
      rw [hwtl, hmsum]
      linarith
    · rw [ite_eq_right hcond] at htne
      simp at htne

end HodgeAtoms
