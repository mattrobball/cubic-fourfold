module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation.convolution_order

public section

open scoped BigOperators

namespace HodgeAtoms

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])

/-- The family translated by a curve exponent `a`: its value at `q + a` is the value of the family
at `q`, and it vanishes at the exponents which are not of this form. -/
noncomputable def curveTranslate {M B H : Type} [AddCommMonoid M] [Zero H] (a : M) (f : M → B → H)
    (q : M) (m : B) : H :=
  open Classical in if h : ∃ q', q' + a = q then f h.choose m else 0

/-- The value of a translated family at a translated exponent. -/
theorem curveTranslate_add {M B H : Type} [AddCommMonoid M] [Zero H]
    (hcan : ∀ a b c : M, a + c = b + c → a = b) (a : M) (f : M → B → H) (q : M) (m : B) :
    curveTranslate a f (q + a) m = f q m := by
  have h : ∃ q', q' + a = q + a := ⟨q, rfl⟩
  exact (dif_pos h).trans (congrArg (f · m) (hcan _ _ _ h.choose_spec))

/-- A translated family vanishes at the exponents which are not translates. -/
theorem curveTranslate_eq_zero {M B H : Type} [AddCommMonoid M] [Zero H] (a : M) (f : M → B → H)
    (q : M) (m : B) (h : ¬ ∃ q', q' + a = q) : curveTranslate a f q m = 0 :=
  dif_neg h

/-- Two translations commute. -/
theorem curveTranslate_comm {M B H : Type} [AddCommMonoid M] [Zero H]
    (hcan : ∀ a b c : M, a + c = b + c → a = b) (a b : M) (f : M → B → H) :
    curveTranslate a (curveTranslate b f) = curveTranslate b (curveTranslate a f) := by
  have key : ∀ (a b : M) (q : M) (m : B), curveTranslate a (curveTranslate b f) q m ≠ 0 →
      ∃ q', q' + b + a = q := by
    intro a b q m h
    obtain ⟨q₁, rfl⟩ : ∃ q', q' + a = q := by
      by_contra hcon
      exact h (curveTranslate_eq_zero a _ q m hcon)
    rw [curveTranslate_add hcan] at h
    obtain ⟨q₂, rfl⟩ : ∃ q', q' + b = q₁ := by
      by_contra hcon
      exact h (curveTranslate_eq_zero b _ q₁ m hcon)
    exact ⟨q₂, rfl⟩
  have hval : ∀ (a b : M) (q' : M) (m : B),
      curveTranslate a (curveTranslate b f) (q' + b + a) m = f q' m := fun a b q' m => by
    rw [curveTranslate_add hcan, curveTranslate_add hcan]
  refine funext₂ fun q m => ?_
  by_cases h1 : ∃ q', q' + b + a = q
  · obtain ⟨q', rfl⟩ := h1
    rw [hval, add_right_comm, hval]
  · by_cases h2 : curveTranslate b (curveTranslate a f) q m = 0
    · rw [h2]
      by_contra h3
      exact h1 (key a b q m h3)
    · obtain ⟨q', hq'⟩ := key b a q m h2
      exact absurd ⟨q', (add_right_comm q' b a).trans hq'⟩ h1

/-- Translation commutes with applying an additive map to the values. -/
theorem curveTranslate_map {M B H G : Type} [AddCommMonoid M] [AddCommGroup H] [AddCommGroup G]
    (a : M) (φ : H →+ G) (f : M → B → H) (q : M) (m : B) :
    φ (curveTranslate a f q m) = curveTranslate a (fun q m => φ (f q m)) q m := by
  unfold curveTranslate
  split_ifs
  · rfl
  · exact map_zero φ

/-- Translation of families of coefficients is additive. -/
theorem curveTranslate_add_family {M B H : Type} [AddCommMonoid M] [AddCommGroup H] (a : M)
    (f f' : M → B → H) :
    curveTranslate a (f + f') = curveTranslate a f + curveTranslate a f' := by
  refine funext₂ fun q m => ?_
  rw [Pi.add_apply, Pi.add_apply]
  unfold curveTranslate
  split_ifs
  · rfl
  · exact (add_zero 0).symm

variable {H : Type} [AddCommGroup H] [Module ℂ H] {M : Type} [AddCommMonoid M]
  [Finset.HasAntidiagonal M] (d : {a : ℕ // 0 < a} → ℕ)

/-- The signed convolution with a kernel commutes with translations of the curve exponents. -/
theorem bulkKernelConvolution_translate (hcan : ∀ a b c : M, a + c = b + c → a = b)
    (K : M → BulkIndex[d] → (H →ₗ[ℂ] H)) (a : M) (f : M → BulkIndex[d] → H) :
    bulkKernelConvolution d K (curveTranslate a f) =
      curveTranslate a (bulkKernelConvolution d K f) := by
  classical
  refine funext₂ fun q m => ?_
  by_cases h : ∃ q', q' + a = q
  · obtain ⟨q', rfl⟩ := h
    rw [curveTranslate_add hcan, bulkKernelConvolution_def, bulkKernelConvolution_def]
    refine (Finset.sum_of_injOn (fun e : M × M => (e.1, e.2 + a)) (fun e _ e' _ hee => ?_)
      (fun e he => ?_) (fun e he hne => ?_) (fun e _ => ?_)).symm
    · have h1 := congrArg Prod.fst hee
      have h2 := congrArg Prod.snd hee
      exact Prod.ext h1 (hcan _ _ _ h2)
    · have he' : e.1 + e.2 = q' := Finset.mem_antidiagonal.mp (Finset.mem_coe.mp he)
      refine Finset.mem_coe.mpr (Finset.mem_antidiagonal.mpr ?_)
      show e.1 + (e.2 + a) = q' + a
      rw [← add_assoc, he']
    · refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun t _ => ?_
      rw [curveTranslate_eq_zero, map_zero, smul_zero]
      rintro ⟨e₂, he₂⟩
      refine hne ⟨(e.1, e₂), Finset.mem_coe.mpr (Finset.mem_antidiagonal.mpr ?_),
        Prod.ext rfl he₂⟩
      have he' := Finset.mem_antidiagonal.mp he
      rw [← he₂, ← add_assoc] at he'
      exact hcan _ _ _ he'
    · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => ?_
      show _ = oddMonomialSign d (m.2 \ t) t •
        K e.1 (p.1, t) (curveTranslate a f (e.2 + a) (p.2, m.2 \ t))
      rw [curveTranslate_add hcan]
  · rw [curveTranslate_eq_zero a _ q m h]
    refine bulkKernelConvolution_map_eq_zero d (AddMonoidHom.id H) K _ q m
      fun e q' μ m' he _ => ?_
    rw [curveTranslate_eq_zero, map_zero, map_zero]
    rintro ⟨q₂, hq₂⟩
    exact h ⟨e + q₂, by rw [add_assoc, hq₂, he]⟩

/-- A family of coefficients vanishes strictly below an index. -/
def VanishesBelow (f : M → BulkIndex[d] → H) (q : M) (m : BulkIndex[d]) : Prop :=
  ∀ q' m', (∃ e, e + q' = q) → m' ≤ m → (q', m') ≠ (q, m) → f q' m' = 0

/-- Unfolding of `VanishesBelow`. -/
theorem vanishesBelow_iff (f : M → BulkIndex[d] → H) (q : M) (m : BulkIndex[d]) :
    VanishesBelow d f q m ↔
      ∀ q' m', (∃ e, e + q' = q) → m' ≤ m → (q', m') ≠ (q, m) → f q' m' = 0 :=
  Iff.rfl

/-- A family with the vanishing property vanishes strictly below the index. -/
theorem vanishesBelow_intro {f : M → BulkIndex[d] → H} {q : M} {m : BulkIndex[d]}
    (h : ∀ q' m', (∃ e, e + q' = q) → m' ≤ m → (q', m') ≠ (q, m) → f q' m' = 0) :
    VanishesBelow d f q m := h

/-- The values of a family which vanishes strictly below an index. -/
theorem VanishesBelow.eq_zero {f : M → BulkIndex[d] → H} {q : M} {m : BulkIndex[d]}
    (h : VanishesBelow d f q m) (q' : M) (m' : BulkIndex[d]) (hq : ∃ e, e + q' = q) (hm : m' ≤ m)
    (hne : (q', m') ≠ (q, m)) : f q' m' = 0 := h q' m' hq hm hne

/-- A family vanishing strictly below an index vanishes strictly below every lower index. -/
theorem VanishesBelow.of_le (wt : M →+ ℝ) (hwt : ∀ q, 0 ≤ wt q)
    (hwtpos : ∀ q : M, q ≠ 0 → 0 < wt q) (hcan : ∀ a b c : M, a + c = b + c → a = b)
    {f : M → BulkIndex[d] → H} {q : M} {m : BulkIndex[d]} (h : VanishesBelow d f q m)
    {q' : M} {m' : BulkIndex[d]} (hq : ∃ e, e + q' = q) (hm : m' ≤ m) :
    VanishesBelow d f q' m' := by
  intro q'' m'' hq' hm' hne
  obtain ⟨e, rfl⟩ := hq
  obtain ⟨e', rfl⟩ := hq'
  refine h q'' m'' ⟨e + e', add_assoc _ _ _⟩ (hm'.trans hm) fun hcon => ?_
  have h1 : q'' = e + (e' + q'') := congrArg Prod.fst hcon
  have h2 : m'' = m := congrArg Prod.snd hcon
  have h3 : e + e' = 0 := hcan _ _ q'' (by rw [add_assoc, ← h1, zero_add])
  have h4 : e' = 0 := by
    by_contra hne'
    have h5 := hwtpos e' hne'
    have h6 := hwt e
    have h7 := congrArg wt h3
    rw [map_add, map_zero] at h7
    exact absurd h7 (ne_of_gt (add_pos_of_nonneg_of_pos h6 h5))
  refine hne (Prod.ext ?_ (le_antisymm hm' (hm.trans_eq h2.symm)))
  show q'' = e' + q''
  rw [h4, zero_add]

/-- At an index below which the family vanishes, the convolution with a unipotent kernel has the
same coefficient as the family. -/
theorem bulkKernelConvolution_lead (hcan : ∀ a b c : M, a + c = b + c → a = b)
    (K : M → BulkIndex[d] → (H →ₗ[ℂ] H)) (hK : K 0 (0, ∅) = LinearMap.id)
    (f : M → BulkIndex[d] → H) (q : M) (m : BulkIndex[d]) (h : VanishesBelow d f q m) :
    bulkKernelConvolution d K f q m = f q m := by
  have h1 := bulkKernelConvolution_map_eq_single d (AddMonoidHom.id H) hcan K f 0 q m
    fun e q' μ m' he hm hne => by
      rw [h q' m' ⟨e, he.trans (zero_add q)⟩ hm fun hcon =>
        hne.elim (fun h => h (congrArg Prod.fst hcon)) (fun h => h (congrArg Prod.snd hcon)),
        map_zero, map_zero]
  rw [zero_add, hK] at h1
  exact h1

/-- The convolution of a family with a unipotent kernel vanishes strictly below an index exactly
when the family does. -/
theorem bulkKernelConvolution_vanishesBelow_iff (wt : M →+ ℝ) (hwt : ∀ q, 0 ≤ wt q)
    (hwtpos : ∀ q : M, q ≠ 0 → 0 < wt q) (hcan : ∀ a b c : M, a + c = b + c → a = b)
    (K : M → BulkIndex[d] → (H →ₗ[ℂ] H)) (hK : K 0 (0, ∅) = LinearMap.id)
    (f : M → BulkIndex[d] → H) (q : M) (m : BulkIndex[d]) :
    VanishesBelow d (bulkKernelConvolution d K f) q m ↔ VanishesBelow d f q m := by
  constructor
  · intro h
    have key : ∀ i : M × BulkIndex[d], (∃ e, e + i.1 = q) → i.2 ≤ m → i ≠ (q, m) →
        f i.1 i.2 = 0 := by
      intro i
      induction i using (bulkIndexBelow_wellFounded d wt hwt hwtpos hcan).induction with
      | _ i ih =>
        intro h1 h2 h3
        have hv : VanishesBelow d f i.1 i.2 := by
          intro q' m' hq' hm' hne
          refine ih (q', m') ⟨hq', hm', hne⟩ ?_ (hm'.trans h2) fun hcon => ?_
          · obtain ⟨e, he⟩ := h1
            obtain ⟨e', he'⟩ := hq'
            exact ⟨e + e', by rw [add_assoc, he', he]⟩
          · refine (bulkIndexBelow_wellFounded d wt hwt hwtpos hcan).asymmetric
              (a := (q', m')) (b := i) ⟨hq', hm', hne⟩ ?_
            rw [hcon]
            exact ⟨h1, h2, h3⟩
        rw [← bulkKernelConvolution_lead d hcan K hK f i.1 i.2 hv]
        exact h i.1 i.2 h1 h2 h3
    exact fun q' m' hq hm hne => key (q', m') hq hm hne
  · intro h q' m' hq hm hne
    rw [bulkKernelConvolution_lead d hcan K hK f q' m'
      (h.of_le d wt hwt hwtpos hcan hq hm)]
    exact h q' m' hq hm hne

end HodgeAtoms
