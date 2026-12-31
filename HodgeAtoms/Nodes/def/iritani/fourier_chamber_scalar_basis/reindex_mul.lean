module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.api
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight.api
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.finiteness
import Mathlib.Algebra.BigOperators.Finprod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.fibre_pushforward_public.fibreSum

public section

namespace HodgeAtoms

/-- A reindexed coefficient equals the finite sum over its fibre. -/
theorem fourierCoefficientReindex_eq_sum_fibre {D T M A : Type*} [AddCommMonoid A]
    {exponent : D → T} {v : D → M → A} {out : T → M → A}
    (h : FourierCoefficientReindex exponent v out) (x : T) (m : M) :
    out x m = ∑ d ∈ (fourierCoefficientReindex_fibre_finite h x m).toFinset, v d m := by
  classical
  have hsupp : Function.support
        (Set.indicator {d : D | exponent d = x} (fun d => v d m)) ⊆
      ↑((fourierCoefficientReindex_fibre_finite h x m).toFinset) := by
    intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    by_cases hdx : exponent d = x
    · rw [Set.indicator_of_mem hdx] at hd
      exact ⟨hdx, hd⟩
    · have hmem : d ∉ {d : D | exponent d = x} := hdx
      rw [Set.indicator_of_notMem hmem] at hd
      exact absurd hd (by simp)
  rw [fourierCoefficientReindex_eq_fibreSum h x m, SourceMapInjective.fibreSum,
    finsum_mem_def, finsum_eq_sum_of_support_subset _ hsupp]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Set.Finite.mem_toFinset] at hd
  exact Set.indicator_of_mem hd.1 _

/-- A nonzero reindexed coefficient comes from a nonzero original coefficient over it. -/
theorem fourierCoefficientReindex_apply_ne_zero {D T M A : Type*} [AddCommMonoid A]
    {exponent : D → T} {v : D → M → A} {out : T → M → A}
    (h : FourierCoefficientReindex exponent v out) {x : T} {m : M}
    (hx : out x m ≠ 0) : ∃ d, exponent d = x ∧ v d m ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  exact hx (fourierCoefficientReindex_eq_zero h x m hcon)

/-- Reindexing along the inclusion `l ↦ (l, 0)` of a family supported in `C` is zero off
the chamber at second coordinate zero. -/
theorem fourierCoefficientReindex_inclusion_supp {L J A : Type*} [AddCommGroup L]
    [AddCommMonoid A] {C : AddSubmonoid L} {v : L → J → A} {rv : (L × ℤ) → J → A}
    (h : FourierCoefficientReindex (fun l : L => (l, (0 : ℤ))) v rv)
    (hv : ∀ l m, l ∉ C → v l m = 0) :
    ∀ x m, x.2 ≠ 0 ∨ x.1 ∉ C → rv x m = 0 := by
  intro x m hx
  obtain ⟨l, k⟩ := x
  have hinj : Function.Injective (fun l : L => (l, (0 : ℤ))) :=
    fun a b hab => congrArg Prod.fst hab
  rcases hx with hk | hl
  · apply fourierCoefficientReindex_eq_zero h
    intro d hd
    exfalso
    apply hk
    have hsnd := congrArg Prod.snd hd
    simpa using hsnd.symm
  · by_cases hk2 : k = 0
    · subst hk2
      rw [fourierCoefficientReindex_apply_of_injective h hinj l m]
      exact hv l m hl
    · apply fourierCoefficientReindex_eq_zero h
      intro d hd
      exfalso
      apply hk2
      have hsnd := congrArg Prod.snd hd
      simpa using hsnd.symm

/-- A chamber scalar has a reindexing along an additive map `lam` into a second lattice,
under the finiteness hypothesis on the second cone. -/
theorem fourierCoefficientReindex_exists_lam
    {L J : Type} [AddCommGroup L] [LinearOrder J] {C E : AddSubmonoid L}
    {weight : L →+ ℤ} {theta : J → ℤ} {lam : L →+ L × ℤ}
    (hE : ∀ (l : L) (B : ℤ), {d | d ∈ C ∧ weight d ≤ B ∧ l - (lam d).1 ∈ E}.Finite)
    {u : ℤ} {c : L → (J →₀ ℕ) → Polynomial ℂ}
    (hc : FourierChamberScalarWeight (C : Set L) weight theta u c) :
    ∃ rc : (L × ℤ) → (J →₀ ℕ) → Polynomial ℂ,
      FourierCoefficientReindex (fun l : L => lam l) c rc := by
  classical
  have hc_iff := (fourierChamberScalarWeight_iff (C : Set L) weight theta u c).mp hc
  refine fourierCoefficientReindex_exists_of_fibre_finite ?_
  intro x m
  refine Set.Finite.subset (s := {d : L | d ∈ C ∧
    weight d ≤ u - (m.sum fun j e => (e : ℤ) * theta j) ∧ x.1 - (lam d).1 ∈ E})
    (hE x.1 _) ?_
  rintro d ⟨hdlam, hdne⟩
  have hdC : d ∈ C := by
    by_contra hnot
    exact hdne (hc_iff.1 d m (Or.inl hnot))
  have hex : ∃ k, (c d m).coeff k ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hdne (Polynomial.ext fun k => by simp [hcon k])
  obtain ⟨k, hk⟩ := hex
  have hEq := hc_iff.2 d m k hk
  have hdw : weight d ≤ u - (m.sum fun j e => (e : ℤ) * theta j) := by
    have hk0 : (0 : ℤ) ≤ 2 * (k : ℤ) := by positivity
    linarith
  have hdE : x.1 - (lam d).1 ∈ E := by
    have h1 : (lam d).1 = x.1 := congrArg Prod.fst hdlam
    rw [h1, sub_self]
    exact zero_mem E
  exact ⟨hdC, hdw, hdE⟩

open scoped Classical in
/-- First step of multiplicativity of reindexing: a reindexed convolution at one target
equals the sum of the source convolution terms over the contributing source pairs. -/
theorem fourierCoefficientReindex_mul_apply {D T J : Type} [AddCommMonoid D] [AddCommMonoid T]
    [LinearOrder J] {theta : J → ℤ} {exponent : D → T}
    (hexp : ∀ a b : D, exponent (a + b) = exponent a + exponent b)
    {c c' cc : D → (J →₀ ℕ) → Polynomial ℂ} {rc rc' rcc : T → (J →₀ ℕ) → Polynomial ℂ}
    (hcc : FourierChamberScalarAction (H := ℂ) theta c c' cc)
    (hrc : FourierCoefficientReindex exponent c rc)
    (hrc' : FourierCoefficientReindex exponent c' rc')
    (hrcc : FourierCoefficientReindex exponent cc rcc)
    (hpairD : ∀ (x : T) (m : J →₀ ℕ),
      {p : (D × (J →₀ ℕ)) × (D × (J →₀ ℕ)) | exponent p.1.1 + exponent p.2.1 = x ∧
        p.1.2 + p.2.2 = m ∧ c p.1.1 p.1.2 ≠ 0 ∧ c' p.2.1 p.2.2 ≠ 0}.Finite)
 (x : T) (m : J →₀ ℕ) :
    rcc x m = ∑ p ∈ (hpairD x m).toFinset,
      (if p.1.2 + p.2.2 = m ∧ (∀ j, Odd (theta j) → m j ≤ 1) then
        bulkKoszulSign theta (p.1.2.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
          ((c p.1.1 p.1.2).map (algebraMap ℂ ℂ) * c' p.2.1 p.2.2)
      else 0) := by
  classical
  set Q : Finset ((D × (J →₀ ℕ)) × (D × (J →₀ ℕ))) := (hpairD x m).toFinset with hQdef
  have hQmem : ∀ p : (D × (J →₀ ℕ)) × (D × (J →₀ ℕ)), p ∈ Q ↔
      exponent p.1.1 + exponent p.2.1 = x ∧ p.1.2 + p.2.2 = m ∧
        c p.1.1 p.1.2 ≠ 0 ∧ c' p.2.1 p.2.2 ≠ 0 :=
    fun p => Set.Finite.mem_toFinset (hpairD x m)
  set P : Finset ((T × (J →₀ ℕ)) × (T × (J →₀ ℕ))) :=
    Q.image (fun p : (D × (J →₀ ℕ)) × (D × (J →₀ ℕ)) =>
      ((exponent p.1.1, p.1.2), (exponent p.2.1, p.2.2))) with hPdef
  set G : ((D × (J →₀ ℕ)) × (D × (J →₀ ℕ))) → Polynomial ℂ := fun p =>
    if p.1.2 + p.2.2 = m ∧ (∀ j, Odd (theta j) → m j ≤ 1) then
      bulkKoszulSign theta (p.1.2.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
        ((c p.1.1 p.1.2).map (algebraMap ℂ ℂ) * c' p.2.1 p.2.2)
    else 0 with hGdef
  set TD : D → ((D × (J →₀ ℕ)) × (D × (J →₀ ℕ))) → Polynomial ℂ := fun d p =>
    if p.1.1 + p.2.1 = d ∧ p.1.2 + p.2.2 = m ∧ (∀ j, Odd (theta j) → m j ≤ 1) then
      bulkKoszulSign theta (p.1.2.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
        ((c p.1.1 p.1.2).map (algebraMap ℂ ℂ) * c' p.2.1 p.2.2)
    else 0 with hTDdef

  have hcc_exp : ∀ d : D, exponent d = x → cc d m = ∑ p ∈ Q, TD d p := by
    intro d hd
    have hspec := fourierChamberScalarAction_spec theta c c' cc hcc d m
    have hsupp : Function.support (fun p => TD d p) ⊆ (Q : Set _) := by
      intro p hp
      rw [Function.mem_support] at hp
      simp only [hTDdef] at hp
      by_cases hcond : p.1.1 + p.2.1 = d ∧ p.1.2 + p.2.2 = m ∧
          (∀ j, Odd (theta j) → m j ≤ 1)
      · rw [if_pos hcond] at hp
        have hmul : (c p.1.1 p.1.2).map (algebraMap ℂ ℂ) * c' p.2.1 p.2.2 ≠ 0 := by
          intro h0
          apply hp
          rw [h0, smul_zero]
        obtain ⟨hc1, hc2⟩ := mul_ne_zero_iff.mp hmul
        have hc1' : c p.1.1 p.1.2 ≠ 0 :=
          fun h0 => hc1 (by rw [h0, Polynomial.map_zero])
        rw [Finset.mem_coe, hQmem]
        refine ⟨?_, hcond.2.1, hc1', hc2⟩
        rw [← hexp, hcond.1, hd]
      · rw [if_neg hcond] at hp
        simp at hp
    rw [hspec.2, finsum_eq_sum_of_support_subset _ hsupp]
  set Ffin : Finset D :=
    (fourierCoefficientReindex_fibre_finite hrcc x m).toFinset with hFdef
  have hgroup : (∑ d ∈ Ffin, cc d m) = ∑ p ∈ Q, G p := by
    set D0 : Finset D := Q.image (fun p : (D × (J →₀ ℕ)) × (D × (J →₀ ℕ)) =>
      p.1.1 + p.2.1) with hD0def
    have hmaps : ∀ p ∈ Q, (fun p : (D × (J →₀ ℕ)) × (D × (J →₀ ℕ)) =>
        p.1.1 + p.2.1) p ∈ D0 :=
      fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩
    have h1 : (∑ p ∈ Q, G p) =
        ∑ d0 ∈ D0, ∑ p ∈ Q.filter (fun p => p.1.1 + p.2.1 = d0), G p :=
      (Finset.sum_fiberwise_of_maps_to hmaps G).symm
    have h2 : ∀ d0 ∈ D0, (∑ p ∈ Q.filter (fun p => p.1.1 + p.2.1 = d0), G p) =
        cc d0 m := by
      intro d0 hd0
      obtain ⟨p0, hp0Q, hp0eq⟩ := Finset.mem_image.mp hd0
      have hexpd0 : exponent d0 = x := by
        rw [← hp0eq, hexp]
        exact ((hQmem p0).mp hp0Q).1
      rw [hcc_exp d0 hexpd0]
      calc (∑ p ∈ Q.filter (fun p => p.1.1 + p.2.1 = d0), G p)
          = ∑ p ∈ Q.filter (fun p => p.1.1 + p.2.1 = d0), TD d0 p := by
            apply Finset.sum_congr rfl
            intro p hp
            rw [Finset.mem_filter] at hp
            simp only [hGdef, hTDdef]
            by_cases hms : p.1.2 + p.2.2 = m ∧ (∀ j, Odd (theta j) → m j ≤ 1)
            · rw [if_pos hms, if_pos ⟨hp.2, hms.1, hms.2⟩]
            · rw [if_neg hms, if_neg (fun h => hms ⟨h.2.1, h.2.2⟩)]
        _ = ∑ p ∈ Q, TD d0 p := by
            apply Finset.sum_subset (Finset.filter_subset _ _)
            intro p hpQ hpnot
            have hsumne : ¬(p.1.1 + p.2.1 = d0 ∧ p.1.2 + p.2.2 = m ∧
                (∀ j, Odd (theta j) → m j ≤ 1)) :=
              fun h => hpnot (Finset.mem_filter.mpr ⟨hpQ, h.1⟩)
            simp only [hTDdef]
            rw [if_neg hsumne]
    have h3 : (∑ d0 ∈ D0, cc d0 m) = ∑ d ∈ Ffin, cc d m := by
      apply (Finset.sum_subset _ _).symm
      · intro d hd
        have hd' := (Set.Finite.mem_toFinset _).mp hd
        obtain ⟨p, hpne⟩ : ∃ p, TD d p ≠ 0 := by
          by_contra hcon
          push_neg at hcon
          apply hd'.2
          rw [(fourierChamberScalarAction_spec theta c c' cc hcc d m).2]
          apply finsum_eq_zero_of_forall_eq_zero
          intro p
          have hp0 := hcon p
          simp only [hTDdef] at hp0
          by_cases hcond : p.1.1 + p.2.1 = d ∧ p.1.2 + p.2.2 = m ∧
              (∀ j, Odd (theta j) → m j ≤ 1)
          · rw [if_pos hcond]
            rw [if_pos hcond] at hp0
            exact hp0
          · rw [if_neg hcond]
        simp only [hTDdef] at hpne
        by_cases hcond : p.1.1 + p.2.1 = d ∧ p.1.2 + p.2.2 = m ∧
            (∀ j, Odd (theta j) → m j ≤ 1)
        · rw [if_pos hcond] at hpne
          have hmul : (c p.1.1 p.1.2).map (algebraMap ℂ ℂ) * c' p.2.1 p.2.2 ≠ 0 := by
            intro h0
            apply hpne
            rw [h0, smul_zero]
          obtain ⟨hc1, hc2⟩ := mul_ne_zero_iff.mp hmul
          have hc1' : c p.1.1 p.1.2 ≠ 0 :=
            fun h0 => hc1 (by rw [h0, Polynomial.map_zero])
          have hpQ : p ∈ Q := (hQmem p).mpr ⟨by rw [← hexp, hcond.1]; exact hd'.1,
            hcond.2.1, hc1', hc2⟩
          exact Finset.mem_image.mpr ⟨p, hpQ, hcond.1⟩
        · rw [if_neg hcond] at hpne
          simp at hpne
      · intro d0 hd0 hd0not
        by_cases hcc0 : cc d0 m = 0
        · exact hcc0
        · exfalso
          apply hd0not
          obtain ⟨p0, hp0Q, hp0eq⟩ := Finset.mem_image.mp hd0
          have hexpd0 : exponent d0 = x := by
            rw [← hp0eq, hexp]
            exact ((hQmem p0).mp hp0Q).1
          exact (Set.Finite.mem_toFinset _).mpr ⟨hexpd0, hcc0⟩
    calc (∑ d ∈ Ffin, cc d m) = ∑ d0 ∈ D0, cc d0 m := h3.symm
      _ = ∑ d0 ∈ D0, ∑ p ∈ Q.filter (fun p => p.1.1 + p.2.1 = d0), G p :=
          Finset.sum_congr rfl (fun d0 hd0 => (h2 d0 hd0).symm)
      _ = ∑ p ∈ Q, G p := h1.symm
  rw [fourierCoefficientReindex_eq_sum_fibre hrcc x m]
  exact hgroup

open scoped Classical in
/-- Expansion of the filtered source sum at one target pair as a double sum over the
fibres of the two reindexings. -/
theorem fourierCoefficientReindex_mul_filter_expand {D T J : Type} [AddCommMonoid D] [AddCommMonoid T]
    [LinearOrder J] {theta : J → ℤ} {exponent : D → T}
    (hexp : ∀ a b : D, exponent (a + b) = exponent a + exponent b)
    {c c' cc : D → (J →₀ ℕ) → Polynomial ℂ} {rc rc' rcc : T → (J →₀ ℕ) → Polynomial ℂ}
    (hcc : FourierChamberScalarAction (H := ℂ) theta c c' cc)
    (hrc : FourierCoefficientReindex exponent c rc)
    (hrc' : FourierCoefficientReindex exponent c' rc')
    (hrcc : FourierCoefficientReindex exponent cc rcc)
    (hpairD : ∀ (x : T) (m : J →₀ ℕ),
      {p : (D × (J →₀ ℕ)) × (D × (J →₀ ℕ)) | exponent p.1.1 + exponent p.2.1 = x ∧
        p.1.2 + p.2.2 = m ∧ c p.1.1 p.1.2 ≠ 0 ∧ c' p.2.1 p.2.2 ≠ 0}.Finite)
 (x : T) (m : J →₀ ℕ) (q : (T × (J →₀ ℕ)) × (T × (J →₀ ℕ)))
(hqx : q.1.1 + q.2.1 = x) (hqm : q.1.2 + q.2.2 = m) (hodd : ∀ j, Odd (theta j) → m j ≤ 1) :
    (∑ p ∈ (hpairD x m).toFinset.filter (fun p =>
        ((exponent p.1.1, p.1.2), (exponent p.2.1, p.2.2)) = q),
      (if p.1.2 + p.2.2 = m ∧ (∀ j, Odd (theta j) → m j ≤ 1) then
        bulkKoszulSign theta (p.1.2.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
          ((c p.1.1 p.1.2).map (algebraMap ℂ ℂ) * c' p.2.1 p.2.2)
      else 0)) =
    ∑ d1 ∈ (fourierCoefficientReindex_fibre_finite hrc q.1.1 q.1.2).toFinset,
      ∑ d2 ∈ (fourierCoefficientReindex_fibre_finite hrc' q.2.1 q.2.2).toFinset,
        bulkKoszulSign theta (q.1.2.toMultiset.sort ++ q.2.2.toMultiset.sort).get •
          ((c d1 q.1.2).map (algebraMap ℂ ℂ) * c' d2 q.2.2) := by
  classical
  set Q : Finset ((D × (J →₀ ℕ)) × (D × (J →₀ ℕ))) := (hpairD x m).toFinset with hQdef
  have hQmem : ∀ p : (D × (J →₀ ℕ)) × (D × (J →₀ ℕ)), p ∈ Q ↔
      exponent p.1.1 + exponent p.2.1 = x ∧ p.1.2 + p.2.2 = m ∧
        c p.1.1 p.1.2 ≠ 0 ∧ c' p.2.1 p.2.2 ≠ 0 :=
    fun p => Set.Finite.mem_toFinset (hpairD x m)
  set G : ((D × (J →₀ ℕ)) × (D × (J →₀ ℕ))) → Polynomial ℂ := fun p =>
    if p.1.2 + p.2.2 = m ∧ (∀ j, Odd (theta j) → m j ≤ 1) then
      bulkKoszulSign theta (p.1.2.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
        ((c p.1.1 p.1.2).map (algebraMap ℂ ℂ) * c' p.2.1 p.2.2)
    else 0 with hGdef
  set F1 : Finset D :=
    (fourierCoefficientReindex_fibre_finite hrc q.1.1 q.1.2).toFinset with hF1def
  set F2 : Finset D :=
    (fourierCoefficientReindex_fibre_finite hrc' q.2.1 q.2.2).toFinset with hF2def
  have hbij : (∑ p ∈ Q.filter (fun p =>
        ((exponent p.1.1, p.1.2), (exponent p.2.1, p.2.2)) = q), G p) =
      ∑ x ∈ F1 ×ˢ F2, G ((x.1, q.1.2), (x.2, q.2.2)) := by
    apply Finset.sum_bij (fun p _ => (p.1.1, p.2.1))
    · intro p hp
      rw [Finset.mem_filter] at hp
      have he1 : exponent p.1.1 = q.1.1 := congrArg (fun t => t.1.1) hp.2
      have he2 : exponent p.2.1 = q.2.1 := congrArg (fun t => t.2.1) hp.2
      have hm1p : p.1.2 = q.1.2 := congrArg (fun t => t.1.2) hp.2
      have hm2p : p.2.2 = q.2.2 := congrArg (fun t => t.2.2) hp.2
      obtain ⟨-, -, hcne, hc'ne⟩ := (hQmem p).mp hp.1
      rw [hm1p] at hcne
      rw [hm2p] at hc'ne
      exact Finset.mem_product.mpr
        ⟨(Set.Finite.mem_toFinset _).mpr ⟨he1, hcne⟩,
          (Set.Finite.mem_toFinset _).mpr ⟨he2, hc'ne⟩⟩
    · intro p₁ hp₁ p₂ hp₂ h
      rw [Finset.mem_filter] at hp₁ hp₂
      have hm1₁ : p₁.1.2 = q.1.2 := congrArg (fun t => t.1.2) hp₁.2
      have hm1₂ : p₂.1.2 = q.1.2 := congrArg (fun t => t.1.2) hp₂.2
      have hm2₁ : p₁.2.2 = q.2.2 := congrArg (fun t => t.2.2) hp₁.2
      have hm2₂ : p₂.2.2 = q.2.2 := congrArg (fun t => t.2.2) hp₂.2
      have h11 : p₁.1.1 = p₂.1.1 := congrArg (fun t : D × D => t.1) h
      have h21 : p₁.2.1 = p₂.2.1 := congrArg (fun t : D × D => t.2) h
      exact Prod.ext (Prod.ext h11 (by rw [hm1₁, hm1₂]))
        (Prod.ext h21 (by rw [hm2₁, hm2₂]))
    · intro x hx
      rw [Finset.mem_product] at hx
      have hx1 := (Set.Finite.mem_toFinset _).mp hx.1
      have hx2 := (Set.Finite.mem_toFinset _).mp hx.2
      refine ⟨((x.1, q.1.2), (x.2, q.2.2)), ?_, Prod.ext rfl rfl⟩
      rw [Finset.mem_filter]
      refine ⟨(hQmem _).mpr ⟨?_, hqm, hx1.2, hx2.2⟩, ?_⟩
      · rw [hx1.1, hx2.1]; exact hqx
      · exact Prod.ext (Prod.ext hx1.1 rfl) (Prod.ext hx2.1 rfl)
    · intro p hp
      rw [Finset.mem_filter] at hp
      have hm1p : p.1.2 = q.1.2 := congrArg (fun t => t.1.2) hp.2
      have hm2p : p.2.2 = q.2.2 := congrArg (fun t => t.2.2) hp.2
      have hemb_eq : ((p.1.1, q.1.2), (p.2.1, q.2.2)) = p :=
        Prod.ext (Prod.ext rfl hm1p.symm) (Prod.ext rfl hm2p.symm)
      congr 1
      exact hemb_eq.symm
  rw [hbij, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro d1 _
  apply Finset.sum_congr rfl
  intro d2 _
  exact if_pos ⟨hqm, hodd⟩


open scoped Classical in
/-- Odd case of the second step of multiplicativity of reindexing at one target pair:
assembly of the double fibre sum into the target convolution term. -/
theorem fourierCoefficientReindex_mul_filter_odd {D T J : Type} [AddCommMonoid D] [AddCommMonoid T]
    [LinearOrder J] {theta : J → ℤ} {exponent : D → T}
    (hexp : ∀ a b : D, exponent (a + b) = exponent a + exponent b)
    {c c' cc : D → (J →₀ ℕ) → Polynomial ℂ} {rc rc' rcc : T → (J →₀ ℕ) → Polynomial ℂ}
    (hcc : FourierChamberScalarAction (H := ℂ) theta c c' cc)
    (hrc : FourierCoefficientReindex exponent c rc)
    (hrc' : FourierCoefficientReindex exponent c' rc')
    (hrcc : FourierCoefficientReindex exponent cc rcc)
    (hpairD : ∀ (x : T) (m : J →₀ ℕ),
      {p : (D × (J →₀ ℕ)) × (D × (J →₀ ℕ)) | exponent p.1.1 + exponent p.2.1 = x ∧
        p.1.2 + p.2.2 = m ∧ c p.1.1 p.1.2 ≠ 0 ∧ c' p.2.1 p.2.2 ≠ 0}.Finite)
 (x : T) (m : J →₀ ℕ) (q : (T × (J →₀ ℕ)) × (T × (J →₀ ℕ)))
(hqx : q.1.1 + q.2.1 = x) (hqm : q.1.2 + q.2.2 = m) (hodd : ∀ j, Odd (theta j) → m j ≤ 1) :
(∑ p ∈ (hpairD x m).toFinset.filter (fun p =>
        ((exponent p.1.1, p.1.2), (exponent p.2.1, p.2.2)) = q),
      (if p.1.2 + p.2.2 = m ∧ (∀ j, Odd (theta j) → m j ≤ 1) then
        bulkKoszulSign theta (p.1.2.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
          ((c p.1.1 p.1.2).map (algebraMap ℂ ℂ) * c' p.2.1 p.2.2)
      else 0)) =
    (if q.1.1 + q.2.1 = x ∧ q.1.2 + q.2.2 = m ∧ (∀ j, Odd (theta j) → m j ≤ 1) then
      bulkKoszulSign theta (q.1.2.toMultiset.sort ++ q.2.2.toMultiset.sort).get •
        ((rc q.1.1 q.1.2).map (algebraMap ℂ ℂ) * rc' q.2.1 q.2.2)
    else 0) := by
  classical
  have hfilter_eq := fourierCoefficientReindex_mul_filter_expand hexp hcc hrc hrc' hrcc
    hpairD x m q hqx hqm hodd
  rw [hfilter_eq, if_pos ⟨hqx, hqm, hodd⟩,
    fourierCoefficientReindex_eq_sum_fibre hrc,
    fourierCoefficientReindex_eq_sum_fibre hrc',
    Polynomial.map_sum, Finset.sum_mul_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro d1 _
  rw [Finset.smul_sum]

open scoped Classical in
/-- Second step of multiplicativity of reindexing at one target: the sum over source
pairs mapping to a fixed target pair equals the target convolution term there. -/
theorem fourierCoefficientReindex_mul_filter {D T J : Type} [AddCommMonoid D] [AddCommMonoid T]
    [LinearOrder J] {theta : J → ℤ} {exponent : D → T}
    (hexp : ∀ a b : D, exponent (a + b) = exponent a + exponent b)
    {c c' cc : D → (J →₀ ℕ) → Polynomial ℂ} {rc rc' rcc : T → (J →₀ ℕ) → Polynomial ℂ}
    (hcc : FourierChamberScalarAction (H := ℂ) theta c c' cc)
    (hrc : FourierCoefficientReindex exponent c rc)
    (hrc' : FourierCoefficientReindex exponent c' rc')
    (hrcc : FourierCoefficientReindex exponent cc rcc)
    (hpairD : ∀ (x : T) (m : J →₀ ℕ),
      {p : (D × (J →₀ ℕ)) × (D × (J →₀ ℕ)) | exponent p.1.1 + exponent p.2.1 = x ∧
        p.1.2 + p.2.2 = m ∧ c p.1.1 p.1.2 ≠ 0 ∧ c' p.2.1 p.2.2 ≠ 0}.Finite)
 (x : T) (m : J →₀ ℕ) (q : (T × (J →₀ ℕ)) × (T × (J →₀ ℕ)))
    (hqP : q ∈ (hpairD x m).toFinset.image
      (fun p : (D × (J →₀ ℕ)) × (D × (J →₀ ℕ)) =>
        ((exponent p.1.1, p.1.2), (exponent p.2.1, p.2.2)))) :
    (∑ p ∈ (hpairD x m).toFinset.filter (fun p =>
        ((exponent p.1.1, p.1.2), (exponent p.2.1, p.2.2)) = q),
      (if p.1.2 + p.2.2 = m ∧ (∀ j, Odd (theta j) → m j ≤ 1) then
        bulkKoszulSign theta (p.1.2.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
          ((c p.1.1 p.1.2).map (algebraMap ℂ ℂ) * c' p.2.1 p.2.2)
      else 0)) =
    (if q.1.1 + q.2.1 = x ∧ q.1.2 + q.2.2 = m ∧ (∀ j, Odd (theta j) → m j ≤ 1) then
      bulkKoszulSign theta (q.1.2.toMultiset.sort ++ q.2.2.toMultiset.sort).get •
        ((rc q.1.1 q.1.2).map (algebraMap ℂ ℂ) * rc' q.2.1 q.2.2)
    else 0) := by
  classical
  set Q : Finset ((D × (J →₀ ℕ)) × (D × (J →₀ ℕ))) := (hpairD x m).toFinset with hQdef
  have hQmem : ∀ p : (D × (J →₀ ℕ)) × (D × (J →₀ ℕ)), p ∈ Q ↔
      exponent p.1.1 + exponent p.2.1 = x ∧ p.1.2 + p.2.2 = m ∧
        c p.1.1 p.1.2 ≠ 0 ∧ c' p.2.1 p.2.2 ≠ 0 :=
    fun p => Set.Finite.mem_toFinset (hpairD x m)
  obtain ⟨p0, hp0Q, hp0ψ⟩ := Finset.mem_image.mp hqP
  have hq1 : exponent p0.1.1 = q.1.1 := congrArg (fun t => t.1.1) hp0ψ
  have hq2 : exponent p0.2.1 = q.2.1 := congrArg (fun t => t.2.1) hp0ψ
  have hm1 : p0.1.2 = q.1.2 := congrArg (fun t => t.1.2) hp0ψ
  have hm2 : p0.2.2 = q.2.2 := congrArg (fun t => t.2.2) hp0ψ
  have hqx : q.1.1 + q.2.1 = x := by
    rw [← hq1, ← hq2]
    exact ((hQmem p0).mp hp0Q).1
  have hqm : q.1.2 + q.2.2 = m := by
    rw [← hm1, ← hm2]
    exact ((hQmem p0).mp hp0Q).2.1
  by_cases hodd : (∀ j, Odd (theta j) → m j ≤ 1)
  · exact fourierCoefficientReindex_mul_filter_odd hexp hcc hrc hrc' hrcc
      hpairD x m q hqx hqm hodd
  · rw [if_neg (fun h => hodd h.2.2)]
    apply Finset.sum_eq_zero
    intro p _
    rw [if_neg (fun h => hodd h.2)]

/-- Reindexing along an additive map is multiplicative for the signed convolution:
the reindexing of a convolution is the convolution of the reindexings, given finiteness
of the contributing pairs on both sides. -/
theorem fourierCoefficientReindex_mul {D T J : Type} [AddCommMonoid D] [AddCommMonoid T]
    [LinearOrder J] {theta : J → ℤ} {exponent : D → T}
    (hexp : ∀ a b : D, exponent (a + b) = exponent a + exponent b)
    {c c' cc : D → (J →₀ ℕ) → Polynomial ℂ} {rc rc' rcc : T → (J →₀ ℕ) → Polynomial ℂ}
    (hcc : FourierChamberScalarAction (H := ℂ) theta c c' cc)
    (hrc : FourierCoefficientReindex exponent c rc)
    (hrc' : FourierCoefficientReindex exponent c' rc')
    (hrcc : FourierCoefficientReindex exponent cc rcc)
    (hpairD : ∀ (x : T) (m : J →₀ ℕ),
      {p : (D × (J →₀ ℕ)) × (D × (J →₀ ℕ)) | exponent p.1.1 + exponent p.2.1 = x ∧
        p.1.2 + p.2.2 = m ∧ c p.1.1 p.1.2 ≠ 0 ∧ c' p.2.1 p.2.2 ≠ 0}.Finite)
    (hpairT : ∀ (x : T) (m : J →₀ ℕ),
      {p : (T × (J →₀ ℕ)) × (T × (J →₀ ℕ)) | p.1.1 + p.2.1 = x ∧
        p.1.2 + p.2.2 = m ∧ rc p.1.1 p.1.2 ≠ 0 ∧ rc' p.2.1 p.2.2 ≠ 0}.Finite) :
    FourierChamberScalarAction (H := ℂ) theta rc rc' rcc := by
  classical
  refine fourierChamberScalarAction_of_spec theta rc rc' rcc ?_
  intro x m
  have hQmem : ∀ p : (D × (J →₀ ℕ)) × (D × (J →₀ ℕ)), p ∈ (hpairD x m).toFinset ↔
      exponent p.1.1 + exponent p.2.1 = x ∧ p.1.2 + p.2.2 = m ∧
        c p.1.1 p.1.2 ≠ 0 ∧ c' p.2.1 p.2.2 ≠ 0 :=
    fun p => Set.Finite.mem_toFinset (hpairD x m)
  have hstep1 : rcc x m = ∑ p ∈ (hpairD x m).toFinset,
      (if p.1.2 + p.2.2 = m ∧ (∀ j, Odd (theta j) → m j ≤ 1) then
        bulkKoszulSign theta (p.1.2.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
          ((c p.1.1 p.1.2).map (algebraMap ℂ ℂ) * c' p.2.1 p.2.2)
      else 0) :=
    fourierCoefficientReindex_mul_apply hexp hcc hrc hrc' hrcc hpairD x m
  have hsupp_body : ∀ p : ((T × (J →₀ ℕ)) × (T × (J →₀ ℕ))),
      (if p.1.1 + p.2.1 = x ∧ p.1.2 + p.2.2 = m ∧ (∀ j, Odd (theta j) → m j ≤ 1) then
        bulkKoszulSign theta (p.1.2.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
          ((rc p.1.1 p.1.2).map (algebraMap ℂ ℂ) * rc' p.2.1 p.2.2)
      else 0) ≠ 0 → p ∈ ((hpairD x m).toFinset.image
        (fun p : (D × (J →₀ ℕ)) × (D × (J →₀ ℕ)) =>
          ((exponent p.1.1, p.1.2), (exponent p.2.1, p.2.2))) :
        Set ((T × (J →₀ ℕ)) × (T × (J →₀ ℕ)))) := by
    intro p hp
    by_cases hcond : p.1.1 + p.2.1 = x ∧ p.1.2 + p.2.2 = m ∧
        (∀ j, Odd (theta j) → m j ≤ 1)
    · rw [if_pos hcond] at hp
      have hmul : (rc p.1.1 p.1.2).map (algebraMap ℂ ℂ) * rc' p.2.1 p.2.2 ≠ 0 := by
        intro h0
        apply hp
        rw [h0, smul_zero]
      have hrcne : rc p.1.1 p.1.2 ≠ 0 :=
        fun h0 => hmul (by rw [h0, Polynomial.map_zero, zero_mul])
      have hrc'ne : rc' p.2.1 p.2.2 ≠ 0 := fun h0 => hmul (by rw [h0, mul_zero])
      obtain ⟨d₁, hd₁lam, hd₁ne⟩ := fourierCoefficientReindex_apply_ne_zero hrc hrcne
      obtain ⟨d₂, hd₂lam, hd₂ne⟩ := fourierCoefficientReindex_apply_ne_zero hrc' hrc'ne
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨((d₁, p.1.2), (d₂, p.2.2)), ?_, ?_⟩
      · rw [hQmem]
        refine ⟨?_, hcond.2.1, hd₁ne, hd₂ne⟩
        rw [hd₁lam, hd₂lam]
        exact hcond.1
      · exact Prod.ext (Prod.ext hd₁lam rfl) (Prod.ext hd₂lam rfl)
    · rw [if_neg hcond] at hp
      simp at hp
  have hmapsP : ∀ p ∈ (hpairD x m).toFinset, (fun p : (D × (J →₀ ℕ)) × (D × (J →₀ ℕ)) =>
      ((exponent p.1.1, p.1.2), (exponent p.2.1, p.2.2))) p ∈
      (hpairD x m).toFinset.image
        (fun p : (D × (J →₀ ℕ)) × (D × (J →₀ ℕ)) =>
          ((exponent p.1.1, p.1.2), (exponent p.2.1, p.2.2))) :=
    fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩
  refine ⟨?_, ?_⟩
  · refine Set.Finite.subset (s := (((hpairD x m).toFinset.image
        (fun p : (D × (J →₀ ℕ)) × (D × (J →₀ ℕ)) =>
          ((exponent p.1.1, p.1.2), (exponent p.2.1, p.2.2)))) :
        Set ((T × (J →₀ ℕ)) × (T × (J →₀ ℕ))))) (Finset.finite_toSet _) ?_
    intro p hp
    rw [Function.mem_support] at hp
    exact hsupp_body p hp
  · rw [hstep1, finsum_eq_sum_of_support_subset _ (s := (hpairD x m).toFinset.image
        (fun p : (D × (J →₀ ℕ)) × (D × (J →₀ ℕ)) =>
          ((exponent p.1.1, p.1.2), (exponent p.2.1, p.2.2)))) ?_,
      ← Finset.sum_fiberwise_of_maps_to hmapsP]
    · apply Finset.sum_congr rfl
      intro q hqP
      exact fourierCoefficientReindex_mul_filter hexp hcc hrc hrc' hrcc hpairD x m q hqP
    · intro p hp
      rw [Function.mem_support] at hp
      exact hsupp_body p hp

open scoped Classical in
/-- The inclusion of a convolution on `L` into `L × ℤ` at second coordinate zero is the
convolution of the inclusions. -/
theorem fourierChamberScalarAction_inclusion {L J : Type} [AddCommGroup L] [LinearOrder J]
    {theta : J → ℤ} {c c' cc : L → (J →₀ ℕ) → Polynomial ℂ}
    {rc rc' rcc : (L × ℤ) → (J →₀ ℕ) → Polynomial ℂ}
    (h : FourierChamberScalarAction (H := ℂ) theta c c' cc)
    (hrc : FourierCoefficientReindex (fun l : L => (l, (0 : ℤ))) c rc)
    (hrc' : FourierCoefficientReindex (fun l : L => (l, (0 : ℤ))) c' rc')
    (hrcc : FourierCoefficientReindex (fun l : L => (l, (0 : ℤ))) cc rcc) :
    FourierChamberScalarAction (H := ℂ) theta rc rc' rcc := by
  have hinj : Function.Injective (fun l : L => (l, (0 : ℤ))) :=
    fun a b hab => congrArg Prod.fst hab
  have hrc_eq : ∀ (d : L) (mm : J →₀ ℕ), rc (d, 0) mm = c d mm :=
    fun d mm => fourierCoefficientReindex_apply_of_injective hrc hinj d mm
  have hrc'_eq : ∀ (d : L) (mm : J →₀ ℕ), rc' (d, 0) mm = c' d mm :=
    fun d mm => fourierCoefficientReindex_apply_of_injective hrc' hinj d mm
  have hrcc_eq : ∀ (d : L) (mm : J →₀ ℕ), rcc (d, 0) mm = cc d mm :=
    fun d mm => fourierCoefficientReindex_apply_of_injective hrcc hinj d mm
  have hrc_supp : ∀ (y : L × ℤ) (mm : J →₀ ℕ), y.2 ≠ 0 → rc y mm = 0 := by
    intro y mm hy
    apply fourierCoefficientReindex_eq_zero hrc
    intro d hd
    exfalso
    apply hy
    have hsnd := congrArg Prod.snd hd
    simpa using hsnd.symm
  have hrc'_supp : ∀ (y : L × ℤ) (mm : J →₀ ℕ), y.2 ≠ 0 → rc' y mm = 0 := by
    intro y mm hy
    apply fourierCoefficientReindex_eq_zero hrc'
    intro d hd
    exfalso
    apply hy
    have hsnd := congrArg Prod.snd hd
    simpa using hsnd.symm
  have hrcc_supp : ∀ (y : L × ℤ) (mm : J →₀ ℕ), y.2 ≠ 0 → rcc y mm = 0 := by
    intro y mm hy
    apply fourierCoefficientReindex_eq_zero hrcc
    intro d hd
    exfalso
    apply hy
    have hsnd := congrArg Prod.snd hd
    simpa using hsnd.symm
  refine fourierChamberScalarAction_of_spec theta rc rc' rcc ?_
  intro x m
  obtain ⟨l, k⟩ := x
  have hs := fourierChamberScalarAction_spec theta c c' cc h l m
  by_cases hk : k = 0
  · subst hk
    have hemb : Function.Injective
        (fun p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) =>
          (((p.1.1, (0 : ℤ)), p.1.2), ((p.2.1, (0 : ℤ)), p.2.2))) := by
      intro p q hpq
      have h1 : p.1.1 = q.1.1 := congrArg (fun t => t.1.1.1) hpq
      have h2 : p.1.2 = q.1.2 := congrArg (fun t => t.1.2) hpq
      have h3 : p.2.1 = q.2.1 := congrArg (fun t => t.2.1.1) hpq
      have h4 : p.2.2 = q.2.2 := congrArg (fun t => t.2.2) hpq
      exact Prod.ext (Prod.ext h1 h2) (Prod.ext h3 h4)
    refine ⟨?_, ?_⟩
    · refine Set.Finite.subset (s := ↑(hs.1.toFinset.image
        (fun p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) =>
          (((p.1.1, (0 : ℤ)), p.1.2), ((p.2.1, (0 : ℤ)), p.2.2))))) (Finset.finite_toSet _) ?_
      intro p hp
      rw [Function.mem_support] at hp
      by_cases hcondT : p.1.1 + p.2.1 = (l, 0) ∧ p.1.2 + p.2.2 = m ∧
          (∀ j, Odd (theta j) → m j ≤ 1)
      · rw [if_pos hcondT] at hp
        have hmul : (rc p.1.1 p.1.2).map (algebraMap ℂ ℂ) * rc' p.2.1 p.2.2 ≠ 0 := by
          intro h0
          apply hp
          rw [h0, smul_zero]
        have hrcne : rc p.1.1 p.1.2 ≠ 0 :=
          fun h0 => hmul (by rw [h0, Polynomial.map_zero, zero_mul])
        have hrc'ne : rc' p.2.1 p.2.2 ≠ 0 := fun h0 => hmul (by rw [h0, mul_zero])
        have hs1 : p.1.1.2 = 0 := by
          by_contra hne
          exact hrcne (hrc_supp _ _ hne)
        have hs2 : p.2.1.2 = 0 := by
          by_contra hne
          exact hrc'ne (hrc'_supp _ _ hne)
        have hfst : p.1.1.1 + p.2.1.1 = l := congrArg Prod.fst hcondT.1
        have hcondL : p.1.1.1 + p.2.1.1 = l ∧ p.1.2 + p.2.2 = m ∧
            (∀ j, Odd (theta j) → m j ≤ 1) := ⟨hfst, hcondT.2.1, hcondT.2.2⟩
        have he1 : rc p.1.1 p.1.2 = c p.1.1.1 p.1.2 := by
          have hpp : p.1.1 = (p.1.1.1, (0 : ℤ)) := Prod.ext rfl hs1
          rw [hpp]
          exact hrc_eq _ _
        have he2 : rc' p.2.1 p.2.2 = c' p.2.1.1 p.2.2 := by
          have hpp : p.2.1 = (p.2.1.1, (0 : ℤ)) := Prod.ext rfl hs2
          rw [hpp]
          exact hrc'_eq _ _
        rw [he1, he2] at hp
        rw [Finset.mem_coe, Finset.mem_image]
        refine ⟨((p.1.1.1, p.1.2), (p.2.1.1, p.2.2)), ?_, ?_⟩
        · rw [Set.Finite.mem_toFinset, Function.mem_support, if_pos hcondL]
          exact hp
        · exact Prod.ext (Prod.ext (Prod.ext rfl hs1.symm) rfl)
            (Prod.ext (Prod.ext rfl hs2.symm) rfl)
      · rw [if_neg hcondT] at hp
        exact absurd hp (by simp)
    rw [hrcc_eq, hs.2, finsum_eq_sum_of_support_subset _ (s := hs.1.toFinset) ?_,
      finsum_eq_sum_of_support_subset _ (s := hs.1.toFinset.image
        (fun p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) =>
          (((p.1.1, (0 : ℤ)), p.1.2), ((p.2.1, (0 : ℤ)), p.2.2)))) ?_,
      Finset.sum_image (fun p _ q _ hpq => hemb hpq)]
    · apply Finset.sum_congr rfl
      intro p _
      by_cases hcondL : p.1.1 + p.2.1 = l ∧ p.1.2 + p.2.2 = m ∧
          (∀ j, Odd (theta j) → m j ≤ 1)
      · have hcondT : ((p.1.1, (0 : ℤ)) : L × ℤ) + ((p.2.1, (0 : ℤ)) : L × ℤ) = (l, 0) ∧
            p.1.2 + p.2.2 = m ∧ (∀ j, Odd (theta j) → m j ≤ 1) :=
          ⟨Prod.ext hcondL.1 (by simp), hcondL.2.1, hcondL.2.2⟩
        rw [if_pos hcondL, if_pos hcondT, hrc_eq, hrc'_eq]
      · have hcondT : ¬(((p.1.1, (0 : ℤ)) : L × ℤ) + ((p.2.1, (0 : ℤ)) : L × ℤ) = (l, 0) ∧
            p.1.2 + p.2.2 = m ∧ (∀ j, Odd (theta j) → m j ≤ 1)) := by
          intro hT
          apply hcondL
          exact ⟨congrArg Prod.fst hT.1, hT.2.1, hT.2.2⟩
        rw [if_neg hcondL, if_neg hcondT]
    · intro p hp
      rw [Function.mem_support] at hp
      by_cases hcondT : p.1.1 + p.2.1 = (l, 0) ∧ p.1.2 + p.2.2 = m ∧
          (∀ j, Odd (theta j) → m j ≤ 1)
      · rw [if_pos hcondT] at hp
        have hmul : (rc p.1.1 p.1.2).map (algebraMap ℂ ℂ) * rc' p.2.1 p.2.2 ≠ 0 := by
          intro h0
          apply hp
          rw [h0, smul_zero]
        have hrcne : rc p.1.1 p.1.2 ≠ 0 :=
          fun h0 => hmul (by rw [h0, Polynomial.map_zero, zero_mul])
        have hrc'ne : rc' p.2.1 p.2.2 ≠ 0 := fun h0 => hmul (by rw [h0, mul_zero])
        have hs1 : p.1.1.2 = 0 := by
          by_contra hne
          exact hrcne (hrc_supp _ _ hne)
        have hs2 : p.2.1.2 = 0 := by
          by_contra hne
          exact hrc'ne (hrc'_supp _ _ hne)
        have hfst : p.1.1.1 + p.2.1.1 = l := congrArg Prod.fst hcondT.1
        have hcondL : p.1.1.1 + p.2.1.1 = l ∧ p.1.2 + p.2.2 = m ∧
            (∀ j, Odd (theta j) → m j ≤ 1) := ⟨hfst, hcondT.2.1, hcondT.2.2⟩
        have he1 : rc p.1.1 p.1.2 = c p.1.1.1 p.1.2 := by
          have hpp : p.1.1 = (p.1.1.1, (0 : ℤ)) := Prod.ext rfl hs1
          rw [hpp]
          exact hrc_eq _ _
        have he2 : rc' p.2.1 p.2.2 = c' p.2.1.1 p.2.2 := by
          have hpp : p.2.1 = (p.2.1.1, (0 : ℤ)) := Prod.ext rfl hs2
          rw [hpp]
          exact hrc'_eq _ _
        rw [he1, he2] at hp
        rw [Finset.mem_coe, Finset.mem_image]
        refine ⟨((p.1.1.1, p.1.2), (p.2.1.1, p.2.2)), ?_, ?_⟩
        · rw [Set.Finite.mem_toFinset, Function.mem_support, if_pos hcondL]
          exact hp
        · exact Prod.ext (Prod.ext (Prod.ext rfl hs1.symm) rfl)
            (Prod.ext (Prod.ext rfl hs2.symm) rfl)
      · rw [if_neg hcondT] at hp
        exact absurd hp (by simp)
    · intro p hp
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      exact hp
  · refine ⟨?_, ?_⟩
    · refine Set.finite_empty.subset ?_
      intro p hp
      rw [Function.mem_support] at hp
      obtain ⟨⟨x₁, m₁⟩, ⟨x₂, m₂⟩⟩ := p
      by_cases hcond : x₁ + x₂ = (l, k) ∧ m₁ + m₂ = m ∧
          (∀ j, Odd (theta j) → m j ≤ 1)
      · rw [if_pos hcond] at hp
        have hsnd : x₁.2 + x₂.2 = k := congrArg Prod.snd hcond.1
        by_cases h1 : x₁.2 ≠ 0
        · rw [hrc_supp _ _ h1] at hp
          simp at hp
        · have h2ne : x₂.2 ≠ 0 := by
            intro h20
            apply hk
            rw [← hsnd, h20]
            simp [show x₁.2 = 0 from not_not.mp h1]
          rw [hrc'_supp _ _ h2ne] at hp
          simp at hp
      · rw [if_neg hcond] at hp
        simp at hp
    · rw [hrcc_supp _ _ hk]
      symm
      apply finsum_eq_zero_of_forall_eq_zero
      rintro ⟨⟨x₁, m₁⟩, ⟨x₂, m₂⟩⟩
      by_cases hcond : x₁ + x₂ = (l, k) ∧ m₁ + m₂ = m ∧
          (∀ j, Odd (theta j) → m j ≤ 1)
      · rw [if_pos hcond]
        have hsnd : x₁.2 + x₂.2 = k := congrArg Prod.snd hcond.1
        by_cases h1 : x₁.2 ≠ 0
        · rw [hrc_supp _ _ h1]
          simp
        · have h2ne : x₂.2 ≠ 0 := by
            intro h20
            apply hk
            rw [← hsnd, h20]
            simp [show x₁.2 = 0 from not_not.mp h1]
          rw [hrc'_supp _ _ h2ne]
          simp
      · rw [if_neg hcond]

end HodgeAtoms
