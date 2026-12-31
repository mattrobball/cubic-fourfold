module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Finsupp.Antidiagonal
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.signs
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star.sign_in.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_family.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.enumeration_exponent
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

public section

open scoped Classical BigOperators

namespace HodgeAtoms

/-- The signed convolution of two `M`-bounded families has finite support at every `(val β, k), m`
and is again `M`-bounded. -/
theorem bulkFamilyProd_bounded
    {L J M : Type} [AddCommGroup L] [LinearOrder J] [AddCommMonoid M] [Finset.HasAntidiagonal M]
    (val : M → L) (hval : Function.Injective val) (hvadd : ∀ x y : M, val (x + y) = val x + val y)
    (θ : J → ℤ) (F G : (L × ℤ) × (J →₀ ℕ) → ℂ)
    (hF0 : ∀ (l : L) (k : ℤ) (m : J →₀ ℕ), l ∉ Set.range val → F ((l, k), m) = 0)
    (hFbd : ∀ (β : M) (m : J →₀ ℕ), ∃ b : ℤ, ∀ k < b, F ((val β, k), m) = 0)
    (hG0 : ∀ (l : L) (k : ℤ) (m : J →₀ ℕ), l ∉ Set.range val → G ((l, k), m) = 0)
    (hGbd : ∀ (β : M) (m : J →₀ ℕ), ∃ b : ℤ, ∀ k < b, G ((val β, k), m) = 0) :
    (∀ (l : L) (k : ℤ) (m : J →₀ ℕ), l ∉ Set.range val → bulkFamilyProd θ F G ((l, k), m) = 0) ∧
    (∀ (β : M) (m : J →₀ ℕ), ∃ b : ℤ, ∀ k < b, bulkFamilyProd θ F G ((val β, k), m) = 0) ∧
    (∀ (β : M) (k : ℤ) (m : J →₀ ℕ),
      (Function.support fun p : ((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ)) =>
        if p.1 + p.2 = ((val β, k), m) then
          (bulkProdSign θ p.1 p.2 : ℂ) * F p.1 * G p.2 else 0).Finite) := by
  choose bF hbF using hFbd
  choose bG hbG using hGbd
  have hzero : ∀ (l : L) (k : ℤ) (m : J →₀ ℕ), l ∉ Set.range val →
      bulkFamilyProd θ F G ((l, k), m) = 0 := by
    intro l k m hl
    rw [bulkFamilyProd_def]
    refine finsum_eq_zero_of_forall_eq_zero fun p => ?_
    by_cases hsum : p.1 + p.2 = ((l, k), m)
    · rw [ite_eq_left hsum]
      by_cases h1 : p.1.1.1 ∈ Set.range val
      · by_cases h2 : p.2.1.1 ∈ Set.range val
        · rcases h1 with ⟨β₁, hβ₁⟩
          rcases h2 with ⟨β₂, hβ₂⟩
          exfalso
          apply hl
          refine ⟨β₁ + β₂, ?_⟩
          have hl' : p.1.1.1 + p.2.1.1 = l := by
            simpa using congrArg (fun q : (L × ℤ) × (J →₀ ℕ) => q.1.1) hsum
          rw [hvadd, hβ₁, hβ₂, hl']
        · rw [hG0 p.2.1.1 p.2.1.2 p.2.2 h2, mul_zero]
      · rw [hF0 p.1.1.1 p.1.1.2 p.1.2 h1, mul_zero, zero_mul]
    · rw [ite_eq_right hsum]
  have hbd : ∀ (β : M) (m : J →₀ ℕ), ∃ b : ℤ, ∀ k < b,
      bulkFamilyProd θ F G ((val β, k), m) = 0 := by
    intro β m
    let S : Finset ((M × M) × ((J →₀ ℕ) × (J →₀ ℕ))) :=
      Finset.antidiagonal β ×ˢ Finset.antidiagonal m
    have hne : S.Nonempty := by
      refine ⟨((0, β), (0, m)), Finset.mem_product.mpr ⟨?_, ?_⟩⟩
      · simp [Finset.mem_antidiagonal]
      · simp [Finset.mem_antidiagonal]
    refine ⟨S.inf' hne fun q => bF q.1.1 q.2.1 + bG q.1.2 q.2.2, fun k hk => ?_⟩
    rw [bulkFamilyProd_def]
    refine finsum_eq_zero_of_forall_eq_zero fun p => ?_
    by_cases hsum : p.1 + p.2 = ((val β, k), m)
    · rw [ite_eq_left hsum]
      by_cases h1 : p.1.1.1 ∈ Set.range val
      · by_cases h2 : p.2.1.1 ∈ Set.range val
        · rcases h1 with ⟨β₁, hβ₁⟩
          rcases h2 with ⟨β₂, hβ₂⟩
          have hβ : β₁ + β₂ = β := hval <| by
            rw [hvadd, hβ₁, hβ₂]
            simpa using congrArg (fun q : (L × ℤ) × (J →₀ ℕ) => q.1.1) hsum
          have hm : p.1.2 + p.2.2 = m := congrArg Prod.snd hsum
          have hk12 : p.1.1.2 + p.2.1.2 = k := by
            simpa using congrArg (fun q : (L × ℤ) × (J →₀ ℕ) => q.1.2) hsum
          have hq : ((β₁, β₂), (p.1.2, p.2.2)) ∈ S :=
            Finset.mem_product.mpr ⟨Finset.mem_antidiagonal.mpr hβ, Finset.mem_antidiagonal.mpr hm⟩
          have hle : S.inf' hne (fun q => bF q.1.1 q.2.1 + bG q.1.2 q.2.2) ≤
              bF β₁ p.1.2 + bG β₂ p.2.2 := Finset.inf'_le _ hq
          have hlt : p.1.1.2 < bF β₁ p.1.2 ∨ p.2.1.2 < bG β₂ p.2.2 := by omega
          rcases hlt with hlt1 | hlt2
          · have hFzero : F p.1 = 0 := by
              have hp1 : p.1 = ((val β₁, p.1.1.2), p.1.2) := Prod.ext (Prod.ext hβ₁.symm rfl) rfl
              rw [hp1]
              exact hbF β₁ p.1.2 p.1.1.2 hlt1
            rw [hFzero, mul_zero, zero_mul]
          · have hGzero : G p.2 = 0 := by
              have hp2 : p.2 = ((val β₂, p.2.1.2), p.2.2) := Prod.ext (Prod.ext hβ₂.symm rfl) rfl
              rw [hp2]
              exact hbG β₂ p.2.2 p.2.1.2 hlt2
            rw [hGzero, mul_zero]
        · rw [hG0 p.2.1.1 p.2.1.2 p.2.2 h2, mul_zero]
      · rw [hF0 p.1.1.1 p.1.1.2 p.1.2 h1, mul_zero, zero_mul]
    · rw [ite_eq_right hsum]
  have hfin : ∀ (β : M) (k : ℤ) (m : J →₀ ℕ),
      (Function.support fun p : ((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ)) =>
        if p.1 + p.2 = ((val β, k), m) then
          (bulkProdSign θ p.1 p.2 : ℂ) * F p.1 * G p.2 else 0).Finite := by
    intro β k m
    let S : Finset ((M × M) × ((J →₀ ℕ) × (J →₀ ℕ))) :=
      Finset.antidiagonal β ×ˢ Finset.antidiagonal m
    let T : Finset (((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ))) :=
      S.biUnion fun q =>
        (Finset.Icc (bF q.1.1 q.2.1) (k - bG q.1.2 q.2.2)).image fun k₁ =>
          (((val q.1.1, k₁), q.2.1), ((val q.1.2, k - k₁), q.2.2))
    refine T.finite_toSet.subset fun p hp => ?_
    rw [Function.mem_support] at hp
    by_cases hsum : p.1 + p.2 = ((val β, k), m)
    · rw [ite_eq_left hsum] at hp
      have hFne : F p.1 ≠ 0 := fun h => hp (by simp [h])
      have hGne : G p.2 ≠ 0 := fun h => hp (by simp [h])
      have h1 : p.1.1.1 ∈ Set.range val := by
        by_contra h
        exact hFne (hF0 p.1.1.1 p.1.1.2 p.1.2 h)
      have h2 : p.2.1.1 ∈ Set.range val := by
        by_contra h
        exact hGne (hG0 p.2.1.1 p.2.1.2 p.2.2 h)
      rcases h1 with ⟨β₁, hβ₁⟩
      rcases h2 with ⟨β₂, hβ₂⟩
      have hβ : β₁ + β₂ = β := hval <| by
        rw [hvadd, hβ₁, hβ₂]
        simpa using congrArg (fun q : (L × ℤ) × (J →₀ ℕ) => q.1.1) hsum
      have hm : p.1.2 + p.2.2 = m := congrArg Prod.snd hsum
      have hk12 : p.1.1.2 + p.2.1.2 = k := by
        simpa using congrArg (fun q : (L × ℤ) × (J →₀ ℕ) => q.1.2) hsum
      have hk1 : bF β₁ p.1.2 ≤ p.1.1.2 := by
        by_contra hlt
        push Not at hlt
        apply hFne
        have hp1 : p.1 = ((val β₁, p.1.1.2), p.1.2) := Prod.ext (Prod.ext hβ₁.symm rfl) rfl
        rw [hp1]
        exact hbF β₁ p.1.2 p.1.1.2 hlt
      have hk2 : bG β₂ p.2.2 ≤ p.2.1.2 := by
        by_contra hlt
        push Not at hlt
        apply hGne
        have hp2 : p.2 = ((val β₂, p.2.1.2), p.2.2) := Prod.ext (Prod.ext hβ₂.symm rfl) rfl
        rw [hp2]
        exact hbG β₂ p.2.2 p.2.1.2 hlt
      rw [Finset.mem_coe, Finset.mem_biUnion]
      refine ⟨((β₁, β₂), (p.1.2, p.2.2)),
        Finset.mem_product.mpr ⟨Finset.mem_antidiagonal.mpr hβ, Finset.mem_antidiagonal.mpr hm⟩,
        Finset.mem_image.mpr ⟨p.1.1.2, Finset.mem_Icc.mpr ⟨hk1, by dsimp only; omega⟩, ?_⟩⟩
      exact Prod.ext (Prod.ext (Prod.ext hβ₁ rfl) rfl)
        (Prod.ext (Prod.ext hβ₂ (by dsimp only; omega)) rfl)
    · rw [ite_eq_right hsum] at hp
      exact absurd rfl hp
  exact ⟨hzero, hbd, hfin⟩

/-- An iterated signed convolution of `M`-bounded families is `M`-bounded and expands as a
finitely supported sum over block lists of the same length. -/
theorem bulkFamilyProdList_expand_bounded
    {L J M : Type} [AddCommGroup L] [LinearOrder J] [AddCommMonoid M] [Finset.HasAntidiagonal M]
    (val : M → L) (hval : Function.Injective val) (hvadd : ∀ x y : M, val (x + y) = val x + val y)
    (θ : J → ℤ) (Fs : List ((L × ℤ) × (J →₀ ℕ) → ℂ))
    (hFs0 : ∀ F ∈ Fs, ∀ (l : L) (k : ℤ) (m : J →₀ ℕ), l ∉ Set.range val → F ((l, k), m) = 0)
    (hFsbd : ∀ F ∈ Fs, ∀ (β : M) (m : J →₀ ℕ), ∃ b : ℤ, ∀ k < b, F ((val β, k), m) = 0) :
    (∀ (l : L) (k : ℤ) (m : J →₀ ℕ), l ∉ Set.range val →
      bulkFamilyProdList θ Fs ((l, k), m) = 0) ∧
    (∀ (β : M) (m : J →₀ ℕ), ∃ b : ℤ, ∀ k < b,
      bulkFamilyProdList θ Fs ((val β, k), m) = 0) ∧
    (∀ (β : M) (k : ℤ) (m : J →₀ ℕ),
      (Function.support fun bs : List ((L × ℤ) × (J →₀ ℕ)) =>
        if bs.length = Fs.length ∧ bs.sum = ((val β, k), m) then
          ((bulkKoszulSign θ ((bs.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
            ((bs.zip Fs).map fun p => p.2 p.1).prod
        else 0).Finite ∧
      bulkFamilyProdList θ Fs ((val β, k), m) =
        ∑ᶠ bs : List ((L × ℤ) × (J →₀ ℕ)),
          if bs.length = Fs.length ∧ bs.sum = ((val β, k), m) then
            ((bulkKoszulSign θ ((bs.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
              ((bs.zip Fs).map fun p => p.2 p.1).prod
          else 0) := by
  have hval0 : val 0 = 0 := by
    have h := hvadd 0 0
    rw [add_zero] at h
    exact add_left_cancel (a := val 0) (by simpa using h.symm)
  induction Fs with
  | nil =>
    refine ⟨?_, ?_, ?_⟩
    · intro l k m hl
      rw [bulkFamilyProdList_nil]
      refine ite_eq_right fun h => hl ⟨0, ?_⟩
      rw [hval0]
      exact (congrArg (fun q : (L × ℤ) × (J →₀ ℕ) => q.1.1) h).symm
    · intro β m
      refine ⟨0, fun k hk => ?_⟩
      rw [bulkFamilyProdList_nil]
      refine ite_eq_right fun h => ?_
      have hk0 : k = 0 := by simpa using congrArg (fun q : (L × ℤ) × (J →₀ ℕ) => q.1.2) h
      omega
    · intro β k m
      refine ⟨(Set.finite_singleton ([] : List ((L × ℤ) × (J →₀ ℕ)))).subset fun bs hbs => ?_, ?_⟩
      · rw [Function.mem_support] at hbs
        by_cases hc : bs.length = ([] : List ((L × ℤ) × (J →₀ ℕ) → ℂ)).length ∧
            bs.sum = ((val β, k), m)
        · exact Set.mem_singleton_iff.mpr (List.eq_nil_of_length_eq_zero hc.1)
        · rw [ite_eq_right hc] at hbs
          exact absurd rfl hbs
      · rw [bulkFamilyProdList_nil]
        symm
        rw [finsum_eq_single (a := ([] : List ((L × ℤ) × (J →₀ ℕ))))]
        · simp [bulkKoszulSign_empty, eq_comm]
        · intro bs hbs
          exact ite_eq_right fun h => hbs (List.eq_nil_of_length_eq_zero h.1)
  | cons F Fs ih =>
    have hF0 := hFs0 F (List.mem_cons_self)
    have hFbd := hFsbd F (List.mem_cons_self)
    have hFs0' : ∀ G ∈ Fs, ∀ (l : L) (k : ℤ) (m : J →₀ ℕ), l ∉ Set.range val → G ((l, k), m) = 0 :=
      fun G hG => hFs0 G (List.mem_cons_of_mem F hG)
    have hFsbd' : ∀ G ∈ Fs, ∀ (β : M) (m : J →₀ ℕ), ∃ b : ℤ, ∀ k < b, G ((val β, k), m) = 0 :=
      fun G hG => hFsbd G (List.mem_cons_of_mem F hG)
    obtain ⟨hih0, hihbd, hihexp⟩ := ih hFs0' hFsbd'
    obtain ⟨hprod0, hprodbd, hprodfin⟩ :=
      bulkFamilyProd_bounded val hval hvadd θ F (bulkFamilyProdList θ Fs) hF0 hFbd hih0 hihbd
    refine ⟨fun l k m hl => by rw [bulkFamilyProdList_cons]; exact hprod0 l k m hl,
      fun β m => by simpa only [bulkFamilyProdList_cons] using hprodbd β m, ?_⟩
    intro β k m
    let term : List ((L × ℤ) × (J →₀ ℕ)) → ℂ := fun bs =>
      if bs.length = (F :: Fs).length ∧ bs.sum = ((val β, k), m) then
        ((bulkKoszulSign θ ((bs.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
          ((bs.zip (F :: Fs)).map fun p => p.2 p.1).prod
      else 0
    let outer : ((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ)) → ℂ := fun p =>
      if p.1 + p.2 = ((val β, k), m) then
        (bulkProdSign θ p.1 p.2 : ℂ) * F p.1 * bulkFamilyProdList θ Fs p.2
      else 0
    let inner (q : (L × ℤ) × (J →₀ ℕ)) : List ((L × ℤ) × (J →₀ ℕ)) → ℂ := fun bs =>
      if bs.length = Fs.length ∧ bs.sum = q then
        ((bulkKoszulSign θ ((bs.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
          ((bs.zip Fs).map fun p => p.2 p.1).prod
      else 0
    have hfin_inner : ∀ q : (L × ℤ) × (J →₀ ℕ), (Function.support (inner q)).Finite := by
      intro q
      by_cases hq : q.1.1 ∈ Set.range val
      · rcases hq with ⟨β₂, hβ₂⟩
        have hqeq : q = ((val β₂, q.1.2), q.2) := Prod.ext (Prod.ext hβ₂.symm rfl) rfl
        rw [hqeq]
        exact (hihexp β₂ q.1.2 q.2).1
      · refine Set.finite_empty.subset fun bs hbs => ?_
        rw [Function.mem_support] at hbs
        dsimp only [inner] at hbs
        by_cases hc : bs.length = Fs.length ∧ bs.sum = q
        · rw [ite_eq_left hc] at hbs
          exfalso
          have hne_prod : ((bs.zip Fs).map fun p => p.2 p.1).prod ≠ 0 := fun h0 =>
            hbs (by simp [h0])
          have hmem_range : ∀ (as : List ((L × ℤ) × (J →₀ ℕ)))
              (Gs : List ((L × ℤ) × (J →₀ ℕ) → ℂ)),
              as.length = Gs.length →
              (∀ G ∈ Gs, ∀ l k m, l ∉ Set.range val → G ((l, k), m) = 0) →
              ((as.zip Gs).map fun p => p.2 p.1).prod ≠ 0 →
              as.sum.1.1 ∈ Set.range val := by
            intro as
            induction as with
            | nil =>
              intro _ _ _ _
              exact ⟨0, hval0⟩
            | cons a as iha =>
              intro Gs hlen hG0' hne
              cases Gs with
              | nil => simp at hlen
              | cons G Gs =>
                rw [List.zip_cons_cons, List.map_cons, List.prod_cons] at hne
                have ha_mem : a.1.1 ∈ Set.range val := by
                  by_contra hnot
                  exact left_ne_zero_of_mul hne (hG0' G List.mem_cons_self a.1.1 a.1.2 a.2 hnot)
                have has_mem : as.sum.1.1 ∈ Set.range val :=
                  iha Gs (by simpa using hlen) (fun G' hG' => hG0' G' (List.mem_cons_of_mem G hG'))
                    (right_ne_zero_of_mul hne)
                rcases ha_mem with ⟨βa, hβa⟩
                rcases has_mem with ⟨βs, hβs⟩
                exact ⟨βa + βs, by rw [hvadd, hβa, hβs]; rfl⟩
          exact hq (hc.2 ▸ hmem_range bs Fs hc.1 hFs0' hne_prod)
        · rw [ite_eq_right hc] at hbs
          exact absurd rfl hbs
    have hval_inner : ∀ q : (L × ℤ) × (J →₀ ℕ), bulkFamilyProdList θ Fs q = ∑ᶠ bs, inner q bs := by
      intro q
      by_cases hq : q.1.1 ∈ Set.range val
      · rcases hq with ⟨β₂, hβ₂⟩
        have hqeq : q = ((val β₂, q.1.2), q.2) := Prod.ext (Prod.ext hβ₂.symm rfl) rfl
        rw [hqeq]
        exact (hihexp β₂ q.1.2 q.2).2
      · rw [hih0 q.1.1 q.1.2 q.2 hq]
        symm
        refine finsum_eq_zero_of_forall_eq_zero fun bs => ?_
        by_contra hne
        have hmem : bs ∈ Function.support (inner q) := Function.mem_support.mpr hne
        have hsub : Function.support (inner q) ⊆ ∅ := by
          intro bs' hbs'
          rw [Function.mem_support] at hbs'
          dsimp only [inner] at hbs'
          by_cases hc : bs'.length = Fs.length ∧ bs'.sum = q
          · rw [ite_eq_left hc] at hbs'
            have hne_prod : ((bs'.zip Fs).map fun p => p.2 p.1).prod ≠ 0 := fun h0 =>
              hbs' (by simp [h0])
            have hmem_range : ∀ (as : List ((L × ℤ) × (J →₀ ℕ)))
                (Gs : List ((L × ℤ) × (J →₀ ℕ) → ℂ)),
                as.length = Gs.length →
                (∀ G ∈ Gs, ∀ l k m, l ∉ Set.range val → G ((l, k), m) = 0) →
                ((as.zip Gs).map fun p => p.2 p.1).prod ≠ 0 →
                as.sum.1.1 ∈ Set.range val := by
              intro as
              induction as with
              | nil => intro _ _ _ _; exact ⟨0, hval0⟩
              | cons a as iha =>
                intro Gs hlen hG0' hne'
                cases Gs with
                | nil => simp at hlen
                | cons G Gs =>
                  rw [List.zip_cons_cons, List.map_cons, List.prod_cons] at hne'
                  have ha_mem : a.1.1 ∈ Set.range val := by
                    by_contra hnot
                    exact left_ne_zero_of_mul hne' (hG0' G List.mem_cons_self a.1.1 a.1.2 a.2 hnot)
                  have has_mem : as.sum.1.1 ∈ Set.range val :=
                    iha Gs (by simpa using hlen) (fun G' hG' => hG0' G' (List.mem_cons_of_mem G hG'))
                      (right_ne_zero_of_mul hne')
                  rcases ha_mem with ⟨βa, hβa⟩
                  rcases has_mem with ⟨βs, hβs⟩
                  exact ⟨βa + βs, by rw [hvadd, hβa, hβs]; rfl⟩
            exact hq (hc.2 ▸ hmem_range bs' Fs hc.1 hFs0' hne_prod)
          · rw [ite_eq_right hc] at hbs'
            exact absurd rfl hbs'
        exact hsub hmem
    -- Bound the support of `term` using `S_p` (from `hprodfin`) and `S_bs` (from `hfin_inner`).
    have hS_p_fin : (Function.support outer).Finite := hprodfin β k m
    -- Actually `outer p` might vanish while `F p.1 ≠ 0` and some `inner p.2 bs ≠ 0` (cancellation in `bulkFamilyProdList`).
    -- Instead, bound `p` using `F p.1 ≠ 0` and `p.2` using the `M`-boundedness of `bulkFamilyProdList`?
    -- Wait: we only know `bFs` for `bulkFamilyProdList`, NOT individual `inner` lower bounds!
    -- So bound `p` directly from `hFbd` and `hFsbd'`!
    have hinner_bd : ∀ (β₂ : M) (m₂ : J →₀ ℕ), ∃ b : ℤ, ∀ k₂ < b,
        ∀ bs : List ((L × ℤ) × (J →₀ ℕ)), inner ((val β₂, k₂), m₂) bs = 0 := by
      have hgen : ∀ (Gs : List ((L × ℤ) × (J →₀ ℕ) → ℂ)),
          (∀ G ∈ Gs, ∀ l k m, l ∉ Set.range val → G ((l, k), m) = 0) →
          (∀ G ∈ Gs, ∀ β m, ∃ b : ℤ, ∀ k < b, G ((val β, k), m) = 0) →
          ∀ (β₂ : M) (m₂ : J →₀ ℕ), ∃ b : ℤ, ∀ k₂ < b,
            ∀ bs : List ((L × ℤ) × (J →₀ ℕ)),
              bs.length = Gs.length → bs.sum = ((val β₂, k₂), m₂) →
              ((bs.zip Gs).map fun p => p.2 p.1).prod = 0 := by
        intro Gs
        induction Gs with
        | nil =>
          intro _ _ β₂ m₂
          refine ⟨0, fun k₂ hk₂ bs hlen hsum => ?_⟩
          have hnil : bs = [] := List.eq_nil_of_length_eq_zero hlen
          subst hnil
          have hk0 : k₂ = 0 := by
            have := congrArg (fun q : (L × ℤ) × (J →₀ ℕ) => q.1.2) hsum
            simpa using this.symm
          omega
        | cons G Gs ihG =>
          intro hG0' hGbd' β₂ m₂
          choose bG hbG using hGbd' G List.mem_cons_self
          have htail := ihG (fun G' hG' => hG0' G' (List.mem_cons_of_mem G hG'))
            (fun G' hG' => hGbd' G' (List.mem_cons_of_mem G hG'))
          choose bT hbT using htail
          let S : Finset ((M × M) × ((J →₀ ℕ) × (J →₀ ℕ))) :=
            Finset.antidiagonal β₂ ×ˢ Finset.antidiagonal m₂
          have hne : S.Nonempty := ⟨((0, β₂), (0, m₂)),
            Finset.mem_product.mpr ⟨by simp [Finset.mem_antidiagonal], by simp [Finset.mem_antidiagonal]⟩⟩
          refine ⟨S.inf' hne fun q => bG q.1.1 q.2.1 + bT q.1.2 q.2.2, fun k₂ hk₂ bs hlen hsum => ?_⟩
          cases bs with
          | nil => simp at hlen
          | cons b bs =>
            rw [List.zip_cons_cons, List.map_cons, List.prod_cons]
            by_cases hb1 : b.1.1 ∈ Set.range val
            · rcases hb1 with ⟨βa, hβa⟩
              by_cases hbs1 : bs.sum.1.1 ∈ Set.range val
              · rcases hbs1 with ⟨βs, hβs⟩
                have hβab : βa + βs = β₂ := hval <| by
                  rw [hvadd, hβa, hβs]
                  have := congrArg (fun q : (L × ℤ) × (J →₀ ℕ) => q.1.1) hsum
                  simpa [List.sum_cons] using this
                have hmab : b.2 + bs.sum.2 = m₂ := by
                  have := congrArg Prod.snd hsum
                  simpa [List.sum_cons] using this
                have hkab : b.1.2 + bs.sum.1.2 = k₂ := by
                  have := congrArg (fun q : (L × ℤ) × (J →₀ ℕ) => q.1.2) hsum
                  simpa [List.sum_cons] using this
                have hq : ((βa, βs), (b.2, bs.sum.2)) ∈ S :=
                  Finset.mem_product.mpr ⟨Finset.mem_antidiagonal.mpr hβab, Finset.mem_antidiagonal.mpr hmab⟩
                have hle := Finset.inf'_le (f := fun q => bG q.1.1 q.2.1 + bT q.1.2 q.2.2) hq
                dsimp only at hle
                have hlt : b.1.2 < bG βa b.2 ∨ bs.sum.1.2 < bT βs bs.sum.2 := by omega
                rcases hlt with hlt1 | hlt2
                · have hb0 : G b = 0 := by
                    have hbeq : b = ((val βa, b.1.2), b.2) := Prod.ext (Prod.ext hβa.symm rfl) rfl
                    rw [hbeq]
                    exact hbG βa b.2 b.1.2 hlt1
                  dsimp only
                  rw [hb0, zero_mul]
                · have hseq : bs.sum = ((val βs, bs.sum.1.2), bs.sum.2) :=
                    Prod.ext (Prod.ext hβs.symm rfl) rfl
                  rw [hbT βs bs.sum.2 bs.sum.1.2 hlt2 bs (by simpa using hlen) hseq, mul_zero]
              · by_contra hne'
                have hmem_range : ∀ (as : List ((L × ℤ) × (J →₀ ℕ)))
                    (Gs' : List ((L × ℤ) × (J →₀ ℕ) → ℂ)),
                    as.length = Gs'.length →
                    (∀ G' ∈ Gs', ∀ l k m, l ∉ Set.range val → G' ((l, k), m) = 0) →
                    ((as.zip Gs').map fun p => p.2 p.1).prod ≠ 0 →
                    as.sum.1.1 ∈ Set.range val := by
                  intro as
                  induction as with
                  | nil => intro _ _ _ _; exact ⟨0, hval0⟩
                  | cons a as iha =>
                    intro Gs' hlen' hG0'' hne''
                    cases Gs' with
                    | nil => simp at hlen'
                    | cons G' Gs' =>
                      rw [List.zip_cons_cons, List.map_cons, List.prod_cons] at hne''
                      have ha_mem : a.1.1 ∈ Set.range val := by
                        by_contra hnot
                        exact left_ne_zero_of_mul hne'' (hG0'' G' List.mem_cons_self a.1.1 a.1.2 a.2 hnot)
                      have has_mem : as.sum.1.1 ∈ Set.range val :=
                        iha Gs' (by simpa using hlen')
                          (fun G'' hG'' => hG0'' G'' (List.mem_cons_of_mem G' hG''))
                          (right_ne_zero_of_mul hne'')
                      rcases ha_mem with ⟨βa', hβa'⟩
                      rcases has_mem with ⟨βs', hβs'⟩
                      exact ⟨βa' + βs', by rw [hvadd, hβa', hβs']; rfl⟩
                exact hbs1 (hmem_range bs Gs (by simpa using hlen)
                  (fun G' hG' => hG0' G' (List.mem_cons_of_mem G hG')) (right_ne_zero_of_mul hne'))
            · dsimp only
              rw [hG0' G List.mem_cons_self b.1.1 b.1.2 b.2 hb1, zero_mul]
      intro β₂ m₂
      obtain ⟨b, hb⟩ := hgen Fs hFs0' hFsbd' β₂ m₂
      refine ⟨b, fun k₂ hk₂ bs => ?_⟩
      dsimp only [inner]
      by_cases hc : bs.length = Fs.length ∧ bs.sum = ((val β₂, k₂), m₂)
      · rw [ite_eq_left hc, hb k₂ hk₂ bs hc.1 hc.2, mul_zero]
      · rw [ite_eq_right hc]
    choose bF hbF using hFbd
    choose bI hbI using hinner_bd
    let S_pair : Finset (((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ))) :=
      (Finset.antidiagonal β ×ˢ Finset.antidiagonal m).biUnion fun q =>
        (Finset.Icc (bF q.1.1 q.2.1) (k - bI q.1.2 q.2.2)).image fun k₁ =>
          (((val q.1.1, k₁), q.2.1), ((val q.1.2, k - k₁), q.2.2))
    have hSp_outer : Function.support outer ⊆ (S_pair : Set _) := by
      intro p hp
      rw [Function.mem_support] at hp
      dsimp only [outer] at hp
      by_cases hsum : p.1 + p.2 = ((val β, k), m)
      · rw [ite_eq_left hsum] at hp
        have hFne : F p.1 ≠ 0 := fun h => hp (by simp [h])
        have hGne : bulkFamilyProdList θ Fs p.2 ≠ 0 := fun h => hp (by simp [h])
        have h1 : p.1.1.1 ∈ Set.range val := by
          by_contra h; exact hFne (hF0 p.1.1.1 p.1.1.2 p.1.2 h)
        have h2 : p.2.1.1 ∈ Set.range val := by
          by_contra h; exact hGne (hih0 p.2.1.1 p.2.1.2 p.2.2 h)
        rcases h1 with ⟨β₁, hβ₁⟩
        rcases h2 with ⟨β₂, hβ₂⟩
        have hβ : β₁ + β₂ = β := hval <| by
          rw [hvadd, hβ₁, hβ₂]
          simpa using congrArg (fun q : (L × ℤ) × (J →₀ ℕ) => q.1.1) hsum
        have hm : p.1.2 + p.2.2 = m := congrArg Prod.snd hsum
        have hk12 : p.1.1.2 + p.2.1.2 = k := by
          simpa using congrArg (fun q : (L × ℤ) × (J →₀ ℕ) => q.1.2) hsum
        have hk1 : bF β₁ p.1.2 ≤ p.1.1.2 := by
          by_contra hlt; push Not at hlt; apply hFne
          have hp1 : p.1 = ((val β₁, p.1.1.2), p.1.2) := Prod.ext (Prod.ext hβ₁.symm rfl) rfl
          rw [hp1]; exact hbF β₁ p.1.2 p.1.1.2 hlt
        have hk2 : bI β₂ p.2.2 ≤ p.2.1.2 := by
          by_contra hlt; push Not at hlt; apply hGne
          rw [hval_inner p.2]
          refine finsum_eq_zero_of_forall_eq_zero fun bs => ?_
          have hp2 : p.2 = ((val β₂, p.2.1.2), p.2.2) := Prod.ext (Prod.ext hβ₂.symm rfl) rfl
          rw [hp2]; exact hbI β₂ p.2.2 p.2.1.2 hlt bs
        rw [Finset.mem_coe, Finset.mem_biUnion]
        refine ⟨((β₁, β₂), (p.1.2, p.2.2)),
          Finset.mem_product.mpr ⟨Finset.mem_antidiagonal.mpr hβ, Finset.mem_antidiagonal.mpr hm⟩,
          Finset.mem_image.mpr ⟨p.1.1.2, Finset.mem_Icc.mpr ⟨hk1, by dsimp only; omega⟩, ?_⟩⟩
        exact Prod.ext (Prod.ext (Prod.ext hβ₁ rfl) rfl) (Prod.ext (Prod.ext hβ₂ (by dsimp only; omega)) rfl)
      · rw [ite_eq_right hsum] at hp; exact absurd rfl hp
    let S_bs : Finset (List ((L × ℤ) × (J →₀ ℕ))) :=
      S_pair.biUnion fun p => (hfin_inner p.2).toFinset.image fun bs => p.1 :: bs
    have hSbs_term : Function.support term ⊆ (S_bs : Set _) := by
      intro bs hbs
      rw [Function.mem_support] at hbs
      dsimp only [term] at hbs
      by_cases hc : bs.length = (F :: Fs).length ∧ bs.sum = ((val β, k), m)
      · cases bs with
        | nil => simp at hc
        | cons b bs' =>
          rw [ite_eq_left hc] at hbs
          rw [List.zip_cons_cons, List.map_cons, List.prod_cons] at hbs
          have hFb : F b ≠ 0 := fun h0 => hbs (by simp [h0])
          have hprod' : ((bs'.zip Fs).map fun p => p.2 p.1).prod ≠ 0 := fun h0 => hbs (by simp [h0])
          have hlen' : bs'.length = Fs.length := by simpa using hc.1
          have hsum' : b + bs'.sum = ((val β, k), m) := by simpa [List.sum_cons] using hc.2
          have h1 : b.1.1 ∈ Set.range val := by
            by_contra h; exact hFb (hF0 b.1.1 b.1.2 b.2 h)
          have h2 : bs'.sum.1.1 ∈ Set.range val := by
            by_contra h
            have hmem : bs' ∈ Function.support (inner bs'.sum) := by
              rw [Function.mem_support]; dsimp only [inner]; rw [ite_eq_left ⟨hlen', rfl⟩]
              refine mul_ne_zero ?_ hprod'
              rw [bulkKoszulSign_blocks_eq]
              exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
            have hzero' := hval_inner bs'.sum
            -- Use direct induction to get range membership:
            have hmem_range : ∀ (as : List ((L × ℤ) × (J →₀ ℕ)))
                (Gs' : List ((L × ℤ) × (J →₀ ℕ) → ℂ)),
                as.length = Gs'.length →
                (∀ G' ∈ Gs', ∀ l k m, l ∉ Set.range val → G' ((l, k), m) = 0) →
                ((as.zip Gs').map fun p => p.2 p.1).prod ≠ 0 →
                as.sum.1.1 ∈ Set.range val := by
              intro as
              induction as with
              | nil => intro _ _ _ _; exact ⟨0, hval0⟩
              | cons a as iha =>
                intro Gs' hlen'' hG0'' hne''
                cases Gs' with
                | nil => simp at hlen''
                | cons G' Gs' =>
                  rw [List.zip_cons_cons, List.map_cons, List.prod_cons] at hne''
                  have ha_mem : a.1.1 ∈ Set.range val := by
                    by_contra hnot
                    exact left_ne_zero_of_mul hne'' (hG0'' G' List.mem_cons_self a.1.1 a.1.2 a.2 hnot)
                  have has_mem : as.sum.1.1 ∈ Set.range val :=
                    iha Gs' (by simpa using hlen'')
                      (fun G'' hG'' => hG0'' G'' (List.mem_cons_of_mem G' hG''))
                      (right_ne_zero_of_mul hne'')
                  rcases ha_mem with ⟨βa', hβa'⟩
                  rcases has_mem with ⟨βs', hβs'⟩
                  exact ⟨βa' + βs', by rw [hvadd, hβa', hβs']; rfl⟩
            exact h (hmem_range bs' Fs hlen' hFs0' hprod')
          rcases h1 with ⟨β₁, hβ₁⟩
          rcases h2 with ⟨β₂, hβ₂⟩
          have hβ : β₁ + β₂ = β := hval <| by
            rw [hvadd, hβ₁, hβ₂]
            simpa using congrArg (fun q : (L × ℤ) × (J →₀ ℕ) => q.1.1) hsum'
          have hm : b.2 + bs'.sum.2 = m := congrArg Prod.snd hsum'
          have hk12 : b.1.2 + bs'.sum.1.2 = k := by
            simpa using congrArg (fun q : (L × ℤ) × (J →₀ ℕ) => q.1.2) hsum'
          have hk1 : bF β₁ b.2 ≤ b.1.2 := by
            by_contra hlt; push Not at hlt; apply hFb
            have hb_eq : b = ((val β₁, b.1.2), b.2) := Prod.ext (Prod.ext hβ₁.symm rfl) rfl
            rw [hb_eq]; exact hbF β₁ b.2 b.1.2 hlt
          have hk2 : bI β₂ bs'.sum.2 ≤ bs'.sum.1.2 := by
            by_contra hlt; push Not at hlt
            have h0 := hbI β₂ bs'.sum.2 bs'.sum.1.2 hlt bs'
            have hs_eq : bs'.sum = ((val β₂, bs'.sum.1.2), bs'.sum.2) :=
              Prod.ext (Prod.ext hβ₂.symm rfl) rfl
            dsimp only [inner] at h0
            rw [ite_eq_left ⟨hlen', hs_eq⟩] at h0
            have hne_s : ((bulkKoszulSign θ ((bs'.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) ≠ 0 := by
              rw [bulkKoszulSign_blocks_eq]; exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
            exact hprod' ((mul_eq_zero.mp h0).resolve_left hne_s)
          have hp_mem : (b, bs'.sum) ∈ S_pair := by
            rw [Finset.mem_biUnion]
            refine ⟨((β₁, β₂), (b.2, bs'.sum.2)),
              Finset.mem_product.mpr ⟨Finset.mem_antidiagonal.mpr hβ, Finset.mem_antidiagonal.mpr hm⟩,
              Finset.mem_image.mpr ⟨b.1.2, Finset.mem_Icc.mpr ⟨hk1, by dsimp only; omega⟩, ?_⟩⟩
            exact Prod.ext (Prod.ext (Prod.ext hβ₁ rfl) rfl)
              (Prod.ext (Prod.ext hβ₂ (by dsimp only; omega)) rfl)
          have hbs'_mem : bs' ∈ (hfin_inner bs'.sum).toFinset := by
            rw [Set.Finite.mem_toFinset, Function.mem_support]
            dsimp only [inner]
            rw [ite_eq_left ⟨hlen', rfl⟩]
            refine mul_ne_zero ?_ hprod'
            rw [bulkKoszulSign_blocks_eq]
            exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
          rw [Finset.mem_coe, Finset.mem_biUnion]
          exact ⟨(b, bs'.sum), hp_mem, Finset.mem_image.mpr ⟨bs', hbs'_mem, rfl⟩⟩
      · rw [ite_eq_right hc] at hbs; exact absurd rfl hbs
    refine ⟨S_bs.finite_toSet.subset hSbs_term, ?_⟩
    rw [bulkFamilyProdList_cons, bulkFamilyProd_def]
    refine (finsum_congr (g := outer) fun p => ?_).trans ?_
    · dsimp only [outer]
      by_cases h : p.1 + p.2 = ((val β, k), m) <;> simp [h]
    change (∑ᶠ p, outer p) = ∑ᶠ bs, term bs
    rw [finsum_eq_sum_of_support_subset _ hSp_outer, finsum_eq_sum_of_support_subset _ hSbs_term]
    have hinner_sum : ∀ p ∈ S_pair,
        outer p = ∑ bs ∈ (hfin_inner p.2).toFinset,
          (if p.1 + p.2 = ((val β, k), m) then
            (bulkProdSign θ p.1 p.2 : ℂ) * F p.1 * inner p.2 bs else 0) := by
      intro p _
      dsimp only [outer]
      by_cases hsum : p.1 + p.2 = ((val β, k), m)
      · rw [ite_eq_left hsum, hval_inner p.2,
          finsum_eq_sum_of_support_subset (inner p.2) (s := (hfin_inner p.2).toFinset)
            (fun x hx => Finset.mem_coe.mpr ((Set.Finite.mem_toFinset _).mpr hx)),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun bs _ => ?_
        rw [ite_eq_left hsum]
      · rw [ite_eq_right hsum]
        symm
        exact Finset.sum_eq_zero fun bs _ => ite_eq_right hsum
    rw [Finset.sum_congr rfl hinner_sum]
    -- Rewrite double sum over `S_pair` and `(hfin_inner p.2).toFinset` into sum over `S_bs`
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun q _ => q.1.1 :: q.2) ?_ ?_ ?_ ?_
    · intro q hq
      rw [Finset.mem_sigma] at hq
      exact Finset.mem_biUnion.mpr ⟨q.1, hq.1, Finset.mem_image.mpr ⟨q.2, hq.2, rfl⟩⟩
    · intro q₁ hq₁ q₂ hq₂ heq
      rw [Finset.mem_sigma] at hq₁ hq₂
      have h1 : q₁.1.1 = q₂.1.1 := List.cons.inj heq |>.1
      have h2 : q₁.2 = q₂.2 := List.cons.inj heq |>.2
      have hq1_sum : q₁.2.sum = q₁.1.2 := by
        have hm := (Set.Finite.mem_toFinset _).mp hq₁.2
        rw [Function.mem_support] at hm
        dsimp only [inner] at hm
        by_contra hne
        exact hm (ite_eq_right fun hc => hne hc.2)
      have hq2_sum : q₂.2.sum = q₂.1.2 := by
        have hm := (Set.Finite.mem_toFinset _).mp hq₂.2
        rw [Function.mem_support] at hm
        dsimp only [inner] at hm
        by_contra hne
        exact hm (ite_eq_right fun hc => hne hc.2)
      exact Sigma.ext (Prod.ext h1 (by rw [← hq1_sum, ← hq2_sum, h2])) (heq_of_eq h2)
    · intro bs hbs
      rw [Finset.mem_biUnion] at hbs
      obtain ⟨p, hp, hbs'⟩ := hbs
      obtain ⟨bs', hbs'', rfl⟩ := Finset.mem_image.mp hbs'
      exact ⟨⟨p, bs'⟩, Finset.mem_sigma.mpr ⟨hp, hbs''⟩, rfl⟩
    · intro q hq
      rw [Finset.mem_sigma] at hq
      have hq_in : q.2.length = Fs.length ∧ q.2.sum = q.1.2 := by
        have hm := (Set.Finite.mem_toFinset _).mp hq.2
        rw [Function.mem_support] at hm
        dsimp only [inner] at hm
        by_contra hne
        exact hm (ite_eq_right hne)
      dsimp only [term, inner]
      rw [ite_eq_left hq_in]
      by_cases hsum : q.1.1 + q.1.2 = ((val β, k), m)
      · have hcond : (q.1.1 :: q.2).length = (F :: Fs).length ∧
            (q.1.1 :: q.2).sum = ((val β, k), m) := by
          refine ⟨by simp [hq_in.1], ?_⟩
          rw [List.sum_cons, hq_in.2, hsum]
        rw [ite_eq_left hsum, ite_eq_left hcond]
        rw [List.zip_cons_cons, List.map_cons, List.prod_cons]
        have hsign : (bulkProdSign θ q.1.1 q.1.2 : ℂ) *
            ((bulkKoszulSign θ ((q.2.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) =
            ((bulkKoszulSign θ (((q.1.1 :: q.2).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) := by
          rw [bulkProdSign_eq, bulkKoszulSign_blocks_eq, bulkKoszulSign_blocks_eq, ← hq_in.2]
          have h1 : (-1 : ℂ) ^ bulkPairsExp θ [q.1.1] = 1 := by
            rw [← bulkKoszulSign_blocks_eq, List.flatMap_singleton, bulkKoszulSign_sort_get, Int.cast_one]
          have happ := bulkPairsExp_append θ [q.1.1] q.2
          rw [List.singleton_append, List.sum_singleton] at happ
          rw [happ, pow_add, pow_add, h1, one_mul]
          push_cast
          ring
        calc (bulkProdSign θ q.1.1 q.1.2 : ℂ) * F q.1.1 *
              (((bulkKoszulSign θ ((q.2.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                ((q.2.zip Fs).map fun p => p.2 p.1).prod)
            = ((bulkProdSign θ q.1.1 q.1.2 : ℂ) *
                ((bulkKoszulSign θ ((q.2.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ)) *
                (F q.1.1 * ((q.2.zip Fs).map fun p => p.2 p.1).prod) := by ring
          _ = _ := by rw [hsign]
      · have hnot : ¬ ((q.1.1 :: q.2).length = (F :: Fs).length ∧
            (q.1.1 :: q.2).sum = ((val β, k), m)) := by
          intro hc
          apply hsum
          have := hc.2
          rwa [List.sum_cons, hq_in.2] at this
        rw [ite_eq_right hsum, ite_eq_right hnot]

/-- Convolving on the left with a point mass at `(l₀, 0)` shifts the first index by `l₀`. -/
theorem bulkFamilyProd_delta_left
    {L J : Type} [AddCommGroup L] [LinearOrder J]
    (θ : J → ℤ) (l₀ : L × ℤ) (G : (L × ℤ) × (J →₀ ℕ) → ℂ)
    (s : (L × ℤ) × (J →₀ ℕ)) :
    bulkFamilyProd θ (fun p => if p = (l₀, 0) then (1 : ℂ) else 0) G s = G (s.1 - l₀, s.2) := by
  rw [bulkFamilyProd_def]
  rw [finsum_eq_single (a := ((l₀, (0 : J →₀ ℕ)), (s.1 - l₀, s.2)))]
  · have hsum : ((l₀, 0) : (L × ℤ) × (J →₀ ℕ)) + (s.1 - l₀, s.2) = s := by
      refine Prod.ext ?_ (zero_add s.2)
      show l₀ + (s.1 - l₀) = s.1
      exact add_sub_cancel l₀ s.1
    have hsign : bulkProdSign θ (l₀, (0 : J →₀ ℕ)) (s.1 - l₀, s.2) = 1 := by
      rw [bulkProdSign_eq, bulkCrossExp_def]
      simp [Finsupp.sum]
    rw [ite_eq_left hsum, hsign, ite_eq_left rfl]
    simp
  · intro p hp
    by_cases hsum : p.1 + p.2 = s
    · rw [ite_eq_left hsum]
      by_cases h1 : p.1 = (l₀, 0)
      · exfalso
        apply hp
        refine Prod.ext h1 ?_
        rw [h1] at hsum
        refine Prod.ext ?_ ?_
        · have hfst : l₀ + p.2.1 = s.1 := congrArg Prod.fst hsum
          exact eq_sub_of_add_eq' hfst
        · have hsnd : (0 : J →₀ ℕ) + p.2.2 = s.2 := congrArg Prod.snd hsum
          rwa [zero_add] at hsnd
      · rw [ite_eq_right h1, mul_zero, zero_mul]
    · rw [ite_eq_right hsum]

/-- Expanding `bulkFamilyProd θ (bulkFamilyProdList θ (Fd :: X :: Us)) Y` for a curve point mass
`Fd` and `M`-bounded families `X`, `Us`, `Y` into a finitely supported sum over `(ψ, φ, Λ₁)`. -/
theorem bulkFamilyProd_left_prodList_expand
    {L J M : Type} [AddCommGroup L] [LinearOrder J] [AddCommMonoid M] [Finset.HasAntidiagonal M]
    (val : M → L) (hval : Function.Injective val) (hvadd : ∀ x y : M, val (x + y) = val x + val y)
    (θ : J → ℤ) (βd : M) (kd : ℤ)
    (X Y : (L × ℤ) × (J →₀ ℕ) → ℂ) (Us : List ((L × ℤ) × (J →₀ ℕ) → ℂ))
    (hX0 : ∀ (l : L) (k : ℤ) (m : J →₀ ℕ), l ∉ Set.range val → X ((l, k), m) = 0)
    (hXbd : ∀ (β : M) (m : J →₀ ℕ), ∃ b : ℤ, ∀ k < b, X ((val β, k), m) = 0)
    (hY0 : ∀ (l : L) (k : ℤ) (m : J →₀ ℕ), l ∉ Set.range val → Y ((l, k), m) = 0)
    (hYbd : ∀ (β : M) (m : J →₀ ℕ), ∃ b : ℤ, ∀ k < b, Y ((val β, k), m) = 0)
    (hUs0 : ∀ U ∈ Us, ∀ (l : L) (k : ℤ) (m : J →₀ ℕ), l ∉ Set.range val → U ((l, k), m) = 0)
    (hUsbd : ∀ U ∈ Us, ∀ (β : M) (m : J →₀ ℕ), ∃ b : ℤ, ∀ k < b, U ((val β, k), m) = 0)
    (β : M) (k : ℤ) (m : J →₀ ℕ) :
    let Fd : (L × ℤ) × (J →₀ ℕ) → ℂ := fun s => if s = ((val βd, kd), 0) then 1 else 0
    (Function.support fun q : ((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ)) × List ((L × ℤ) × (J →₀ ℕ)) =>
      if ((val βd, kd), 0) + q.1 + q.2.1 + q.2.2.sum = ((val β, k), m) ∧ q.2.2.length = Us.length then
        (bulkProdSign θ (((val βd, kd), 0) + q.2.1 + q.2.2.sum) q.1 : ℂ) *
          ((bulkKoszulSign θ (((q.2.1 :: q.2.2).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
          X q.2.1 * ((q.2.2.zip Us).map fun p => p.2 p.1).prod * Y q.1
      else 0).Finite ∧
    bulkFamilyProd θ (bulkFamilyProdList θ (Fd :: X :: Us)) Y ((val β, k), m) =
      ∑ᶠ q : ((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ)) × List ((L × ℤ) × (J →₀ ℕ)),
        if ((val βd, kd), 0) + q.1 + q.2.1 + q.2.2.sum = ((val β, k), m) ∧ q.2.2.length = Us.length then
          (bulkProdSign θ (((val βd, kd), 0) + q.2.1 + q.2.2.sum) q.1 : ℂ) *
            ((bulkKoszulSign θ (((q.2.1 :: q.2.2).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
            X q.2.1 * ((q.2.2.zip Us).map fun p => p.2 p.1).prod * Y q.1
        else 0 := by
  intro Fd
  have hFd0 : ∀ (l : L) (k' : ℤ) (m' : J →₀ ℕ), l ∉ Set.range val → Fd ((l, k'), m') = 0 := by
    intro l k' m' hl
    dsimp only [Fd]
    refine ite_eq_right fun h => hl ⟨βd, ?_⟩
    exact (congrArg (fun q : (L × ℤ) × (J →₀ ℕ) => q.1.1) h).symm
  have hFdbd : ∀ (β' : M) (m' : J →₀ ℕ), ∃ b : ℤ, ∀ k' < b, Fd ((val β', k'), m') = 0 := by
    intro β' m'
    refine ⟨kd, fun k' hk' => ?_⟩
    dsimp only [Fd]
    refine ite_eq_right fun h => ?_
    have hk_eq : k' = kd := congrArg (fun q : (L × ℤ) × (J →₀ ℕ) => q.1.2) h
    omega
  -- Express `bulkFamilyProd θ (bulkFamilyProdList θ (Fd :: X :: Us)) Y` as
  -- `bulkFamilyProdList θ [Fd, X, ..., Y]`? No, better: directly expand `bulkFamilyProdList θ (Fd :: X :: Us)`
  -- and use `bulkFamilyProd_bounded` on `Fd :: X :: Us` and `Y`!
  -- Actually, even simpler: `bulkFamilyProd θ (bulkFamilyProdList θ (Fd :: X :: Us)) Y` IS
  -- `bulkFamilyProdList θ (Fd :: X :: (Us ++ [Y]))`? Not quite (parenthesization differs by sign?
  -- No, `bulkKoszulSign_blocks_eq` says `bulkFamilyProd` IS associative up to... actually it IS associative!).
  -- Let's just use `bulkFamilyProdList_expand_bounded` on `Fd :: X :: Us` and `bulkFamilyProd_bounded`!
  have hAll0 : ∀ F ∈ (Fd :: X :: Us), ∀ (l : L) (k' : ℤ) (m' : J →₀ ℕ), l ∉ Set.range val → F ((l, k'), m') = 0 := by
    intro F hF
    rcases List.mem_cons.mp hF with rfl | hF
    · exact hFd0
    · rcases List.mem_cons.mp hF with rfl | hF
      · exact hX0
      · exact hUs0 F hF
  have hAllbd : ∀ F ∈ (Fd :: X :: Us), ∀ (β' : M) (m' : J →₀ ℕ), ∃ b : ℤ, ∀ k' < b, F ((val β', k'), m') = 0 := by
    intro F hF
    rcases List.mem_cons.mp hF with rfl | hF
    · exact hFdbd
    · rcases List.mem_cons.mp hF with rfl | hF
      · exact hXbd
      · exact hUsbd F hF
  have hassoc : ∀ (F G H : (L × ℤ) × (J →₀ ℕ) → ℂ),
      (∀ (l : L) (k' : ℤ) (m' : J →₀ ℕ), l ∉ Set.range val → F ((l, k'), m') = 0) →
      (∀ (β' : M) (m' : J →₀ ℕ), ∃ b : ℤ, ∀ k' < b, F ((val β', k'), m') = 0) →
      (∀ (l : L) (k' : ℤ) (m' : J →₀ ℕ), l ∉ Set.range val → G ((l, k'), m') = 0) →
      (∀ (β' : M) (m' : J →₀ ℕ), ∃ b : ℤ, ∀ k' < b, G ((val β', k'), m') = 0) →
      (∀ (l : L) (k' : ℤ) (m' : J →₀ ℕ), l ∉ Set.range val → H ((l, k'), m') = 0) →
      (∀ (β' : M) (m' : J →₀ ℕ), ∃ b : ℤ, ∀ k' < b, H ((val β', k'), m') = 0) →
      ∀ (s : (L × ℤ) × (J →₀ ℕ)),
        bulkFamilyProd θ (bulkFamilyProd θ F G) H s =
          bulkFamilyProd θ F (bulkFamilyProd θ G H) s := by
    intro F G H hF0 hFbd hG0 hGbd hH0 hHbd s
    obtain ⟨hFG0, hFGbd, hFGfin⟩ := bulkFamilyProd_bounded val hval hvadd θ F G hF0 hFbd hG0 hGbd
    obtain ⟨hGH0, hGHbd, hGHfin⟩ := bulkFamilyProd_bounded val hval hvadd θ G H hG0 hGbd hH0 hHbd
    obtain ⟨hL0, -, hLfin⟩ := bulkFamilyProd_bounded val hval hvadd θ (bulkFamilyProd θ F G) H hFG0 hFGbd hH0 hHbd
    obtain ⟨hR0, -, hRfin⟩ := bulkFamilyProd_bounded val hval hvadd θ F (bulkFamilyProd θ G H) hF0 hFbd hGH0 hGHbd
    by_cases hs : s.1.1 ∈ Set.range val
    · rcases hs with ⟨βs, hβs⟩
      have hseq : s = ((val βs, s.1.2), s.2) := Prod.ext (Prod.ext hβs.symm rfl) rfl
      rw [hseq]
      -- Expand both sides as finite sums over triples `(a, b, c)` with `a + b + c = ((val βs, s.1.2), s.2)`.
      choose bF hbF using hFbd
      choose bG hbG using hGbd
      choose bH hbH using hHbd
      let S3 : Finset (((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ))) :=
        (Finset.antidiagonal βs ×ˢ Finset.antidiagonal s.2).biUnion fun q =>
          (Finset.antidiagonal q.1.1 ×ˢ Finset.antidiagonal q.2.1).biUnion fun q1 =>
            (Finset.Icc (bF q1.1.1 q1.2.1) (s.1.2 - bG q1.1.2 q1.2.2 - bH q.1.2 q.2.2)).biUnion fun k1 =>
              (Finset.Icc (bG q1.1.2 q1.2.2) (s.1.2 - k1 - bH q.1.2 q.2.2)).image fun k2 =>
                (((val q1.1.1, k1), q1.2.1), ((val q1.1.2, k2), q1.2.2),
                  ((val q.1.2, s.1.2 - k1 - k2), q.2.2))
      let f3 : (((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ))) → ℂ :=
        fun t => if t.1 + t.2.1 + t.2.2 = ((val βs, s.1.2), s.2) then
          ((-1 : ℂ) ^ bulkPairsExp θ [t.1, t.2.1, t.2.2]) * F t.1 * G t.2.1 * H t.2.2 else 0
      have hS3_supp : ∀ (a b c : (L × ℤ) × (J →₀ ℕ)),
          a + b + c = ((val βs, s.1.2), s.2) → F a ≠ 0 → G b ≠ 0 → H c ≠ 0 → (a, b, c) ∈ S3 := by
        intro a b c hsum ha hb hc
        have ha1 : a.1.1 ∈ Set.range val := by by_contra h; exact ha (hF0 a.1.1 a.1.2 a.2 h)
        have hb1 : b.1.1 ∈ Set.range val := by by_contra h; exact hb (hG0 b.1.1 b.1.2 b.2 h)
        have hc1 : c.1.1 ∈ Set.range val := by by_contra h; exact hc (hH0 c.1.1 c.1.2 c.2 h)
        rcases ha1 with ⟨βa, hβa⟩
        rcases hb1 with ⟨βb, hβb⟩
        rcases hc1 with ⟨βc, hβc⟩
        have hβ : (βa + βb) + βc = βs := hval <| by
          rw [hvadd, hvadd, hβa, hβb, hβc]
          simpa using congrArg (fun q : (L × ℤ) × (J →₀ ℕ) => q.1.1) hsum
        have hm : (a.2 + b.2) + c.2 = s.2 := congrArg Prod.snd hsum
        have hk : (a.1.2 + b.1.2) + c.1.2 = s.1.2 := by
          simpa using congrArg (fun q : (L × ℤ) × (J →₀ ℕ) => q.1.2) hsum
        have hka : bF βa a.2 ≤ a.1.2 := by
          by_contra hlt; push Not at hlt; apply ha
          rw [show a = ((val βa, a.1.2), a.2) from Prod.ext (Prod.ext hβa.symm rfl) rfl]
          exact hbF βa a.2 a.1.2 hlt
        have hkb : bG βb b.2 ≤ b.1.2 := by
          by_contra hlt; push Not at hlt; apply hb
          rw [show b = ((val βb, b.1.2), b.2) from Prod.ext (Prod.ext hβb.symm rfl) rfl]
          exact hbG βb b.2 b.1.2 hlt
        have hkc : bH βc c.2 ≤ c.1.2 := by
          by_contra hlt; push Not at hlt; apply hc
          rw [show c = ((val βc, c.1.2), c.2) from Prod.ext (Prod.ext hβc.symm rfl) rfl]
          exact hbH βc c.2 c.1.2 hlt
        rw [Finset.mem_biUnion]
        refine ⟨((βa + βb, βc), (a.2 + b.2, c.2)),
          Finset.mem_product.mpr ⟨Finset.mem_antidiagonal.mpr hβ, Finset.mem_antidiagonal.mpr hm⟩, ?_⟩
        rw [Finset.mem_biUnion]
        refine ⟨((βa, βb), (a.2, b.2)),
          Finset.mem_product.mpr ⟨Finset.mem_antidiagonal.mpr rfl, Finset.mem_antidiagonal.mpr rfl⟩, ?_⟩
        rw [Finset.mem_biUnion]
        refine ⟨a.1.2, Finset.mem_Icc.mpr ⟨hka, by dsimp only; omega⟩, ?_⟩
        rw [Finset.mem_image]
        refine ⟨b.1.2, Finset.mem_Icc.mpr ⟨hkb, by dsimp only; omega⟩, ?_⟩
        exact Prod.ext (Prod.ext (Prod.ext hβa rfl) rfl)
          (Prod.ext (Prod.ext (Prod.ext hβb rfl) rfl) (Prod.ext (Prod.ext hβc (by dsimp only; omega)) rfl))
      have hsing1 : ∀ x : (L × ℤ) × (J →₀ ℕ), (-1 : ℂ) ^ bulkPairsExp θ [x] = 1 := fun x => by
        rw [← bulkKoszulSign_blocks_eq, List.flatMap_singleton, bulkKoszulSign_sort_get, Int.cast_one]
      have hsignL : ∀ a b c : (L × ℤ) × (J →₀ ℕ),
          (bulkProdSign θ (a + b) c : ℂ) * (bulkProdSign θ a b : ℂ) =
            (-1 : ℂ) ^ bulkPairsExp θ [a, b, c] := by
        intro a b c
        rw [bulkProdSign_eq, bulkProdSign_eq]
        have h1 := bulkPairsExp_append θ [a, b] [c]
        have h2 := bulkPairsExp_append θ [a] [b]
        rw [show ([a, b] : List ((L × ℤ) × (J →₀ ℕ))) ++ [c] = [a, b, c] from rfl] at h1
        rw [show ([a] : List ((L × ℤ) × (J →₀ ℕ))) ++ [b] = [a, b] from rfl] at h2
        rw [h1, h2]
        simp only [List.sum_cons, List.sum_nil, add_zero, pow_add, hsing1]
        push_cast
        ring
      have hsignR : ∀ a b c : (L × ℤ) × (J →₀ ℕ),
          (bulkProdSign θ a (b + c) : ℂ) * (bulkProdSign θ b c : ℂ) =
            (-1 : ℂ) ^ bulkPairsExp θ [a, b, c] := by
        intro a b c
        rw [bulkProdSign_eq, bulkProdSign_eq]
        have h1 := bulkPairsExp_append θ [a] [b, c]
        have h2 := bulkPairsExp_append θ [b] [c]
        rw [show ([a] : List ((L × ℤ) × (J →₀ ℕ))) ++ [b, c] = [a, b, c] from rfl] at h1
        rw [show ([b] : List ((L × ℤ) × (J →₀ ℕ))) ++ [c] = [b, c] from rfl] at h2
        rw [h1, h2]
        simp only [List.sum_cons, List.sum_nil, add_zero, pow_add, hsing1]
        push_cast
        ring
      have hLHS : bulkFamilyProd θ (bulkFamilyProd θ F G) H ((val βs, s.1.2), s.2) =
          ∑ t ∈ S3, f3 t := by
        rw [bulkFamilyProd_def]
        let S_out : Finset (((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ))) :=
          (hLfin βs s.1.2 s.2).toFinset ∪ S3.image fun t => (t.1 + t.2.1, t.2.2)
        let gL : ((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ)) → ℂ := fun p =>
          if p.1 + p.2 = ((val βs, s.1.2), s.2) then
            (bulkProdSign θ p.1 p.2 : ℂ) * bulkFamilyProd θ F G p.1 * H p.2 else 0
        refine (finsum_congr (g := gL) fun p => ?_).trans ?_
        · dsimp only [gL]
          by_cases h : p.1 + p.2 = ((val βs, s.1.2), s.2) <;> simp [h]
        refine (finsum_eq_sum_of_support_subset gL (s := S_out) (fun p hp =>
          Finset.mem_coe.mpr (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr hp)))).trans ?_
        have hstep : ∀ p ∈ S_out,
            (if p.1 + p.2 = ((val βs, s.1.2), s.2) then
              (bulkProdSign θ p.1 p.2 : ℂ) * bulkFamilyProd θ F G p.1 * H p.2 else 0) =
            ∑ t ∈ S3.filter (fun t => t.1 + t.2.1 = p.1 ∧ t.2.2 = p.2), f3 t := by
          intro p _
          by_cases hsum : p.1 + p.2 = ((val βs, s.1.2), s.2)
          · rw [ite_eq_left hsum]
            by_cases hp1 : p.1.1.1 ∈ Set.range val
            · rcases hp1 with ⟨β1, hβ1⟩
              have hp1eq : p.1 = ((val β1, p.1.1.2), p.1.2) := Prod.ext (Prod.ext hβ1.symm rfl) rfl
              have hfin_p1 : (Function.support fun q : ((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ)) =>
                  if q.1 + q.2 = p.1 then (bulkProdSign θ q.1 q.2 : ℂ) * F q.1 * G q.2 else 0).Finite := by
                rw [hp1eq]; exact hFGfin β1 p.1.1.2 p.1.2
              let S_in : Finset (((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ))) :=
                hfin_p1.toFinset ∪
                  (S3.filter (fun t => t.1 + t.2.1 = p.1 ∧ t.2.2 = p.2)).image fun t => (t.1, t.2.1)
              have hFG_eq : bulkFamilyProd θ F G p.1 = ∑ q ∈ S_in,
                  if q.1 + q.2 = p.1 then (bulkProdSign θ q.1 q.2 : ℂ) * F q.1 * G q.2 else 0 := by
                rw [bulkFamilyProd_def]
                refine (finsum_congr (g := fun q => if q.1 + q.2 = p.1 then
                    (bulkProdSign θ q.1 q.2 : ℂ) * F q.1 * G q.2 else 0) fun q => ?_).trans ?_
                · by_cases h : q.1 + q.2 = p.1 <;> simp [h]
                exact finsum_eq_sum_of_support_subset _ (s := S_in) (fun q hq =>
                  Finset.mem_coe.mpr (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr hq)))
              rw [hFG_eq, Finset.mul_sum, Finset.sum_mul]
              symm
              refine Finset.sum_bij_ne_zero (fun t _ _ => (t.1, t.2.1)) ?_ ?_ ?_ ?_
              · intro t ht _
                exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, ht, rfl⟩)
              · intro t₁ ht₁ _ t₂ ht₂ _ heq
                have h1 := (Finset.mem_filter.mp ht₁).2
                have h2 := (Finset.mem_filter.mp ht₂).2
                exact Prod.ext (Prod.mk.inj heq).1
                  (Prod.ext (Prod.mk.inj heq).2 (h1.2.trans h2.2.symm))
              · intro q _ hqne
                by_cases hqsum : q.1 + q.2 = p.1
                · rw [ite_eq_left hqsum] at hqne
                  have hFne : F q.1 ≠ 0 := fun h => hqne (by simp [h])
                  have hGne : G q.2 ≠ 0 := fun h => hqne (by simp [h])
                  have hHne : H p.2 ≠ 0 := fun h => hqne (by simp [h])
                  have htot : q.1 + q.2 + p.2 = ((val βs, s.1.2), s.2) := by rw [hqsum, hsum]
                  refine ⟨(q.1, q.2, p.2),
                    Finset.mem_filter.mpr ⟨hS3_supp q.1 q.2 p.2 htot hFne hGne hHne, hqsum, rfl⟩,
                    ?_, rfl⟩
                  dsimp only [f3]; rw [ite_eq_left htot]
                  have hsign_ne : (-1 : ℂ) ^ bulkPairsExp θ [q.1, q.2, p.2] ≠ 0 :=
                    pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
                  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hsign_ne hFne) hGne) hHne
                · rw [ite_eq_right hqsum] at hqne; simp at hqne
              · intro t ht _
                obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp ht).2
                have htot : t.1 + t.2.1 + t.2.2 = ((val βs, s.1.2), s.2) := by rw [h1, h2, hsum]
                dsimp only [f3]
                rw [ite_eq_left htot, ite_eq_left h1, ← h1, ← h2]
                calc ((-1 : ℂ) ^ bulkPairsExp θ [t.1, t.2.1, t.2.2]) * F t.1 * G t.2.1 * H t.2.2
                    = ((bulkProdSign θ (t.1 + t.2.1) t.2.2 : ℂ) * (bulkProdSign θ t.1 t.2.1 : ℂ)) *
                        F t.1 * G t.2.1 * H t.2.2 := by rw [hsignL]
                  _ = _ := by ring
            · rw [hFG0 p.1.1.1 p.1.1.2 p.1.2 hp1, mul_zero, zero_mul]
              symm
              refine Finset.sum_eq_zero fun t ht => ?_
              obtain ⟨h1, _⟩ := (Finset.mem_filter.mp ht).2
              dsimp only [f3]
              by_cases htot : t.1 + t.2.1 + t.2.2 = ((val βs, s.1.2), s.2)
              · rw [ite_eq_left htot]
                by_cases ha1 : t.1.1.1 ∈ Set.range val
                · by_cases hb1 : t.2.1.1.1 ∈ Set.range val
                  · rcases ha1 with ⟨βa, hβa⟩; rcases hb1 with ⟨βb, hβb⟩
                    exfalso; apply hp1; refine ⟨βa + βb, ?_⟩
                    rw [hvadd, hβa, hβb]
                    exact congrArg (fun q : (L × ℤ) × (J →₀ ℕ) => q.1.1) h1
                  · rw [hG0 t.2.1.1.1 t.2.1.1.2 t.2.1.2 hb1, mul_zero, zero_mul]
                · rw [hF0 t.1.1.1 t.1.1.2 t.1.2 ha1, mul_zero, zero_mul, zero_mul]
              · rw [ite_eq_right htot]
          · rw [ite_eq_right hsum]
            symm
            refine Finset.sum_eq_zero fun t ht => ?_
            obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp ht).2
            dsimp only [f3]
            exact ite_eq_right fun htot => hsum (by rw [← h1, ← h2, htot])
        refine (Finset.sum_congr rfl hstep).trans ?_
        rw [← Finset.sum_fiberwise_of_maps_to (s := S3) (t := S_out)
          (g := fun t => (t.1 + t.2.1, t.2.2))
          (fun t ht => Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, ht, rfl⟩))]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr ?_ fun _ _ => rfl
        ext t; simp [Prod.ext_iff]
      have hRHS : bulkFamilyProd θ F (bulkFamilyProd θ G H) ((val βs, s.1.2), s.2) =
          ∑ t ∈ S3, f3 t := by
        rw [bulkFamilyProd_def]
        let S_out : Finset (((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ))) :=
          (hRfin βs s.1.2 s.2).toFinset ∪ S3.image fun t => (t.1, t.2.1 + t.2.2)
        let gR : ((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ)) → ℂ := fun p =>
          if p.1 + p.2 = ((val βs, s.1.2), s.2) then
            (bulkProdSign θ p.1 p.2 : ℂ) * F p.1 * bulkFamilyProd θ G H p.2 else 0
        refine (finsum_congr (g := gR) fun p => ?_).trans ?_
        · dsimp only [gR]
          by_cases h : p.1 + p.2 = ((val βs, s.1.2), s.2) <;> simp [h]
        refine (finsum_eq_sum_of_support_subset gR (s := S_out) (fun p hp =>
          Finset.mem_coe.mpr (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr hp)))).trans ?_
        have hstep : ∀ p ∈ S_out,
            (if p.1 + p.2 = ((val βs, s.1.2), s.2) then
              (bulkProdSign θ p.1 p.2 : ℂ) * F p.1 * bulkFamilyProd θ G H p.2 else 0) =
            ∑ t ∈ S3.filter (fun t => t.1 = p.1 ∧ t.2.1 + t.2.2 = p.2), f3 t := by
          intro p _
          by_cases hsum : p.1 + p.2 = ((val βs, s.1.2), s.2)
          · rw [ite_eq_left hsum]
            by_cases hp2 : p.2.1.1 ∈ Set.range val
            · rcases hp2 with ⟨β2, hβ2⟩
              have hp2eq : p.2 = ((val β2, p.2.1.2), p.2.2) := Prod.ext (Prod.ext hβ2.symm rfl) rfl
              have hfin_p2 : (Function.support fun q : ((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ)) =>
                  if q.1 + q.2 = p.2 then (bulkProdSign θ q.1 q.2 : ℂ) * G q.1 * H q.2 else 0).Finite := by
                rw [hp2eq]; exact hGHfin β2 p.2.1.2 p.2.2
              let S_in : Finset (((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ))) :=
                hfin_p2.toFinset ∪
                  (S3.filter (fun t => t.1 = p.1 ∧ t.2.1 + t.2.2 = p.2)).image fun t => (t.2.1, t.2.2)
              have hGH_eq : bulkFamilyProd θ G H p.2 = ∑ q ∈ S_in,
                  if q.1 + q.2 = p.2 then (bulkProdSign θ q.1 q.2 : ℂ) * G q.1 * H q.2 else 0 := by
                rw [bulkFamilyProd_def]
                refine (finsum_congr (g := fun q => if q.1 + q.2 = p.2 then
                    (bulkProdSign θ q.1 q.2 : ℂ) * G q.1 * H q.2 else 0) fun q => ?_).trans ?_
                · by_cases h : q.1 + q.2 = p.2 <;> simp [h]
                exact finsum_eq_sum_of_support_subset _ (s := S_in) (fun q hq =>
                  Finset.mem_coe.mpr (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr hq)))
              rw [hGH_eq, Finset.mul_sum]
              symm
              refine Finset.sum_bij_ne_zero (fun t _ _ => (t.2.1, t.2.2)) ?_ ?_ ?_ ?_
              · intro t ht _
                exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, ht, rfl⟩)
              · intro t₁ ht₁ _ t₂ ht₂ _ heq
                have h1 := (Finset.mem_filter.mp ht₁).2
                have h2 := (Finset.mem_filter.mp ht₂).2
                exact Prod.ext (h1.1.trans h2.1.symm)
                  (Prod.ext (Prod.mk.inj heq).1 (Prod.mk.inj heq).2)
              · intro q _ hqne
                by_cases hqsum : q.1 + q.2 = p.2
                · rw [ite_eq_left hqsum] at hqne
                  have hFne : F p.1 ≠ 0 := fun h => hqne (by simp [h])
                  have hGne : G q.1 ≠ 0 := fun h => hqne (by simp [h])
                  have hHne : H q.2 ≠ 0 := fun h => hqne (by simp [h])
                  have htot : p.1 + q.1 + q.2 = ((val βs, s.1.2), s.2) := by
                    rw [add_assoc, hqsum, hsum]
                  refine ⟨(p.1, q.1, q.2),
                    Finset.mem_filter.mpr ⟨hS3_supp p.1 q.1 q.2 htot hFne hGne hHne, rfl, hqsum⟩,
                    ?_, rfl⟩
                  dsimp only [f3]; rw [ite_eq_left htot]
                  have hsign_ne : (-1 : ℂ) ^ bulkPairsExp θ [p.1, q.1, q.2] ≠ 0 :=
                    pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
                  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hsign_ne hFne) hGne) hHne
                · rw [ite_eq_right hqsum] at hqne; simp at hqne
              · intro t ht _
                obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp ht).2
                have htot : t.1 + t.2.1 + t.2.2 = ((val βs, s.1.2), s.2) := by
                  rw [add_assoc, h1, h2, hsum]
                dsimp only [f3]
                rw [ite_eq_left htot, ite_eq_left h2, ← h1, ← h2]
                calc ((-1 : ℂ) ^ bulkPairsExp θ [t.1, t.2.1, t.2.2]) * F t.1 * G t.2.1 * H t.2.2
                    = ((bulkProdSign θ t.1 (t.2.1 + t.2.2) : ℂ) * (bulkProdSign θ t.2.1 t.2.2 : ℂ)) *
                        F t.1 * G t.2.1 * H t.2.2 := by rw [hsignR]
                  _ = _ := by ring
            · rw [hGH0 p.2.1.1 p.2.1.2 p.2.2 hp2, mul_zero]
              symm
              refine Finset.sum_eq_zero fun t ht => ?_
              obtain ⟨_, h2⟩ := (Finset.mem_filter.mp ht).2
              dsimp only [f3]
              by_cases htot : t.1 + t.2.1 + t.2.2 = ((val βs, s.1.2), s.2)
              · rw [ite_eq_left htot]
                by_cases hb1 : t.2.1.1.1 ∈ Set.range val
                · by_cases hc1 : t.2.2.1.1 ∈ Set.range val
                  · rcases hb1 with ⟨βb, hβb⟩; rcases hc1 with ⟨βc, hβc⟩
                    exfalso; apply hp2; refine ⟨βb + βc, ?_⟩
                    rw [hvadd, hβb, hβc]
                    exact congrArg (fun q : (L × ℤ) × (J →₀ ℕ) => q.1.1) h2
                  · rw [hH0 t.2.2.1.1 t.2.2.1.2 t.2.2.2 hc1, mul_zero]
                · rw [hG0 t.2.1.1.1 t.2.1.1.2 t.2.1.2 hb1, mul_zero, zero_mul]
              · rw [ite_eq_right htot]
          · rw [ite_eq_right hsum]
            symm
            refine Finset.sum_eq_zero fun t ht => ?_
            obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp ht).2
            dsimp only [f3]
            exact ite_eq_right fun htot => hsum (by rw [← h1, ← h2, ← add_assoc, htot])
        refine (Finset.sum_congr rfl hstep).trans ?_
        rw [← Finset.sum_fiberwise_of_maps_to (s := S3) (t := S_out)
          (g := fun t => (t.1, t.2.1 + t.2.2))
          (fun t ht => Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, ht, rfl⟩))]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr ?_ fun _ _ => rfl
        ext t; simp [Prod.ext_iff]
      exact hLHS.trans hRHS.symm
    · rw [hL0 s.1.1 s.1.2 s.2 hs, hR0 s.1.1 s.1.2 s.2 hs]
  have hprod_append : ∀ (Gs : List ((L × ℤ) × (J →₀ ℕ) → ℂ)),
      (∀ G ∈ Gs, ∀ (l : L) (k' : ℤ) (m' : J →₀ ℕ), l ∉ Set.range val → G ((l, k'), m') = 0) →
      (∀ G ∈ Gs, ∀ (β' : M) (m' : J →₀ ℕ), ∃ b : ℤ, ∀ k' < b, G ((val β', k'), m') = 0) →
      ∀ s : (L × ℤ) × (J →₀ ℕ),
        bulkFamilyProd θ (bulkFamilyProdList θ Gs) Y s =
          bulkFamilyProdList θ (Gs ++ [Y]) s := by
    intro Gs
    induction Gs with
    | nil =>
      intro _ _ s
      rw [List.nil_append, bulkFamilyProdList_cons, bulkFamilyProdList_nil]
      have hL : bulkFamilyProd θ (fun p => if p = 0 then (1 : ℂ) else 0) Y s = Y s := by
        have h := bulkFamilyProd_delta_left θ 0 Y s
        have hfun : (fun p : (L × ℤ) × (J →₀ ℕ) => if p = 0 then (1 : ℂ) else 0) =
            (fun p => if p = ((0 : L × ℤ), (0 : J →₀ ℕ)) then 1 else 0) :=
          funext fun p => by
            have h0eq : ((0 : L × ℤ), (0 : J →₀ ℕ)) = (0 : (L × ℤ) × (J →₀ ℕ)) := rfl
            rw [h0eq]
        rw [hfun, h]; simp
      have hR : bulkFamilyProd θ Y (fun p => if p = 0 then (1 : ℂ) else 0) s = Y s := by
        rw [bulkFamilyProd_def, finsum_eq_single (a := (s, (0 : (L × ℤ) × (J →₀ ℕ))))]
        · have hsign : bulkProdSign θ s 0 = 1 := by
            rw [bulkProdSign_eq, bulkCrossExp_def]; simp [Finsupp.sum]
          simp [hsign]
        · intro p hp
          by_cases hsum : p.1 + p.2 = s
          · rw [ite_eq_left hsum]
            by_cases hp2 : p.2 = 0
            · exfalso; apply hp
              exact Prod.ext (by simpa [hp2] using hsum) hp2
            · rw [ite_eq_right hp2, mul_zero]
          · rw [ite_eq_right hsum]
      convert hL.trans hR.symm
    | cons G Gs ihG =>
      intro hG0' hGbd' s
      rw [List.cons_append, bulkFamilyProdList_cons, bulkFamilyProdList_cons]
      have hG0 := hG0' G List.mem_cons_self
      have hGbd := hGbd' G List.mem_cons_self
      have hGs0 : ∀ G' ∈ Gs, ∀ (l : L) (k' : ℤ) (m' : J →₀ ℕ), l ∉ Set.range val → G' ((l, k'), m') = 0 :=
        fun G' hG' => hG0' G' (List.mem_cons_of_mem G hG')
      have hGsbd : ∀ G' ∈ Gs, ∀ (β' : M) (m' : J →₀ ℕ), ∃ b : ℤ, ∀ k' < b, G' ((val β', k'), m') = 0 :=
        fun G' hG' => hGbd' G' (List.mem_cons_of_mem G hG')
      obtain ⟨hL0, hLbd, -⟩ := bulkFamilyProdList_expand_bounded val hval hvadd θ Gs hGs0 hGsbd
      rw [hassoc G (bulkFamilyProdList θ Gs) Y hG0 hGbd hL0 hLbd hY0 hYbd s]
      have heq : bulkFamilyProd θ (bulkFamilyProdList θ Gs) Y = bulkFamilyProdList θ (Gs ++ [Y]) :=
        funext fun s' => ihG hGs0 hGsbd s'
      rw [heq]
  have hFull0 : ∀ F ∈ ((Fd :: X :: Us) ++ [Y]),
      ∀ (l : L) (k' : ℤ) (m' : J →₀ ℕ), l ∉ Set.range val → F ((l, k'), m') = 0 := by
    intro F hF
    rcases List.mem_append.mp hF with hF | hF
    · exact hAll0 F hF
    · rw [List.mem_singleton.mp hF]; exact hY0
  have hFullbd : ∀ F ∈ ((Fd :: X :: Us) ++ [Y]),
      ∀ (β' : M) (m' : J →₀ ℕ), ∃ b : ℤ, ∀ k' < b, F ((val β', k'), m') = 0 := by
    intro F hF
    rcases List.mem_append.mp hF with hF | hF
    · exact hAllbd F hF
    · rw [List.mem_singleton.mp hF]; exact hYbd
  obtain ⟨-, -, hexp⟩ := bulkFamilyProdList_expand_bounded val hval hvadd θ
    ((Fd :: X :: Us) ++ [Y]) hFull0 hFullbd
  obtain ⟨hfin_bs, hval_bs⟩ := hexp β k m
  let enc : ((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ)) × List ((L × ℤ) × (J →₀ ℕ)) →
      List ((L × ℤ) × (J →₀ ℕ)) := fun q => ((val βd, kd), 0) :: q.2.1 :: (q.2.2 ++ [q.1])
  have henc_inj : Function.Injective enc := by
    intro q₁ q₂ h
    dsimp only [enc] at h
    have h1 := List.cons.inj h |>.2
    have h2 := List.cons.inj h1 |>.1
    have h3 := List.cons.inj h1 |>.2
    have h4 := List.append_inj_left' h3 rfl
    have h5 := List.append_inj_right' h3 rfl
    exact Prod.ext (List.cons.inj h5).1 (Prod.ext h2 h4)
  have hterm_eq : ∀ q : ((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ)) × List ((L × ℤ) × (J →₀ ℕ)),
      (if (enc q).length = ((Fd :: X :: Us) ++ [Y]).length ∧ (enc q).sum = ((val β, k), m) then
        ((bulkKoszulSign θ (((enc q).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
          (((enc q).zip ((Fd :: X :: Us) ++ [Y])).map fun p => p.2 p.1).prod
      else 0) =
      (if ((val βd, kd), 0) + q.1 + q.2.1 + q.2.2.sum = ((val β, k), m) ∧ q.2.2.length = Us.length then
        (bulkProdSign θ (((val βd, kd), 0) + q.2.1 + q.2.2.sum) q.1 : ℂ) *
          ((bulkKoszulSign θ (((q.2.1 :: q.2.2).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
          X q.2.1 * ((q.2.2.zip Us).map fun p => p.2 p.1).prod * Y q.1
      else 0) := by
    intro q
    have hlen_iff : (enc q).length = ((Fd :: X :: Us) ++ [Y]).length ↔ q.2.2.length = Us.length := by
      simp [enc]
    have hsum_eq : (enc q).sum = ((val βd, kd), 0) + q.1 + q.2.1 + q.2.2.sum := by
      dsimp only [enc]
      rw [List.sum_cons, List.sum_cons, List.sum_append, List.sum_singleton]
      abel
    have hcond_iff : ((enc q).length = ((Fd :: X :: Us) ++ [Y]).length ∧ (enc q).sum = ((val β, k), m)) ↔
        (((val βd, kd), 0) + q.1 + q.2.1 + q.2.2.sum = ((val β, k), m) ∧ q.2.2.length = Us.length) := by
      rw [hlen_iff, hsum_eq, and_comm]
    by_cases hc : ((val βd, kd), 0) + q.1 + q.2.1 + q.2.2.sum = ((val β, k), m) ∧ q.2.2.length = Us.length
    · rw [ite_eq_left (hcond_iff.mpr hc), ite_eq_left hc]
      have hzip : ((enc q).zip ((Fd :: X :: Us) ++ [Y])).map (fun p => p.2 p.1) =
          [Fd ((val βd, kd), 0), X q.2.1] ++ (q.2.2.zip Us).map (fun p => p.2 p.1) ++ [Y q.1] := by
        dsimp only [enc]
        rw [List.cons_append, List.cons_append, List.zip_cons_cons, List.zip_cons_cons,
          List.zip_append hc.2, List.zip_cons_cons, List.zip_nil_left]
        simp
      have hprod : (((enc q).zip ((Fd :: X :: Us) ++ [Y])).map fun p => p.2 p.1).prod =
          X q.2.1 * ((q.2.2.zip Us).map fun p => p.2 p.1).prod * Y q.1 := by
        rw [hzip, List.prod_append, List.prod_append]
        simp [Fd]
      have hsign : ((bulkKoszulSign θ (((enc q).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) =
          (bulkProdSign θ (((val βd, kd), 0) + q.2.1 + q.2.2.sum) q.1 : ℂ) *
            ((bulkKoszulSign θ (((q.2.1 :: q.2.2).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) := by
        rw [bulkKoszulSign_blocks_eq, bulkKoszulSign_blocks_eq, bulkProdSign_eq]
        have hsing1 : ∀ x : (L × ℤ) × (J →₀ ℕ), (-1 : ℂ) ^ bulkPairsExp θ [x] = 1 := fun x => by
          rw [← bulkKoszulSign_blocks_eq, List.flatMap_singleton, bulkKoszulSign_sort_get, Int.cast_one]
        have hpe1 := bulkPairsExp_append θ [((val βd, kd), (0 : J →₀ ℕ))] ((q.2.1 :: q.2.2) ++ [q.1])
        have hpe2 := bulkPairsExp_append θ (q.2.1 :: q.2.2) [q.1]
        have h0 : bulkCrossExp θ (0 : J →₀ ℕ) ((q.2.1 :: q.2.2) ++ [q.1]).sum.2 = 0 := by
          rw [bulkCrossExp_def]; simp [Finsupp.sum]
        have hsnd : (((val βd, kd), (0 : J →₀ ℕ)) + q.2.1 + q.2.2.sum).2 = (q.2.1 :: q.2.2).sum.2 := by
          simp [List.sum_cons, Prod.snd_add]
        have henc_eq : enc q = [((val βd, kd), (0 : J →₀ ℕ))] ++ ((q.2.1 :: q.2.2) ++ [q.1]) := rfl
        rw [henc_eq, hpe1, List.sum_singleton, h0, add_zero, hpe2, List.sum_singleton, hsnd]
        simp only [pow_add, hsing1]
        push_cast
        ring
      rw [hprod, hsign]
      ring
    · rw [ite_eq_right (fun h => hc (hcond_iff.mp h)), ite_eq_right hc]
  have hfin_q : (Function.support fun q : ((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ)) × List ((L × ℤ) × (J →₀ ℕ)) =>
      if ((val βd, kd), 0) + q.1 + q.2.1 + q.2.2.sum = ((val β, k), m) ∧ q.2.2.length = Us.length then
        (bulkProdSign θ (((val βd, kd), 0) + q.2.1 + q.2.2.sum) q.1 : ℂ) *
          ((bulkKoszulSign θ (((q.2.1 :: q.2.2).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
          X q.2.1 * ((q.2.2.zip Us).map fun p => p.2 p.1).prod * Y q.1
      else 0).Finite := by
    refine (hfin_bs.preimage henc_inj.injOn).subset fun q hq => ?_
    rw [Set.mem_preimage, Function.mem_support, hterm_eq q]
    exact hq
  refine ⟨hfin_q, ?_⟩
  rw [hprod_append (Fd :: X :: Us) hAll0 hAllbd ((val β, k), m), hval_bs]
  -- Every supported `bs` is in the range of `enc`!
  have hsupp_range : Function.support (fun bs : List ((L × ℤ) × (J →₀ ℕ)) =>
      if bs.length = ((Fd :: X :: Us) ++ [Y]).length ∧ bs.sum = ((val β, k), m) then
        ((bulkKoszulSign θ ((bs.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
          ((bs.zip ((Fd :: X :: Us) ++ [Y])).map fun p => p.2 p.1).prod
      else 0) ⊆ Set.range enc := by
    intro bs hbs
    rw [Function.mem_support] at hbs
    by_cases hc : bs.length = ((Fd :: X :: Us) ++ [Y]).length ∧ bs.sum = ((val β, k), m)
    · rw [ite_eq_left hc] at hbs
      cases bs with
      | nil => simp at hc
      | cons b0 bs1 =>
        cases bs1 with
        | nil => simp at hc
        | cons φ rest =>
          have hne_rest : rest ≠ [] := by
            intro hnil; subst hnil; simp at hc
          let Λ₁ := rest.dropLast
          let ψ := rest.getLast hne_rest
          have hrest : rest = Λ₁ ++ [ψ] := (List.dropLast_append_getLast hne_rest).symm
          have hb0 : b0 = ((val βd, kd), 0) := by
            by_contra hne
            apply hbs
            rw [List.cons_append, List.zip_cons_cons, List.map_cons, List.prod_cons]
            dsimp only
            have h0 : Fd b0 = 0 := ite_eq_right hne
            rw [h0, zero_mul, mul_zero]
          refine ⟨(ψ, φ, Λ₁), ?_⟩
          dsimp only [enc]
          rw [hb0, hrest]
    · rw [ite_eq_right hc] at hbs; exact absurd rfl hbs
  rw [finsum_eq_sum_of_support_subset _ (s := hfin_bs.toFinset)
    (fun bs hbs => (Set.Finite.mem_toFinset _).mpr hbs)]
  rw [finsum_eq_sum_of_support_subset _ (s := hfin_q.toFinset)
    (fun q hq => (Set.Finite.mem_toFinset _).mpr hq)]
  symm
  refine Finset.sum_bij (fun q _ => enc q) ?_ ?_ ?_ ?_
  · intro q hq
    rw [Set.Finite.mem_toFinset, Function.mem_support, hterm_eq q]
    exact (Set.Finite.mem_toFinset _).mp hq
  · intro q₁ _ q₂ _ h; exact henc_inj h
  · intro bs hbs
    have hbs' := (Set.Finite.mem_toFinset _).mp hbs
    obtain ⟨q, rfl⟩ := hsupp_range hbs'
    refine ⟨q, ?_, rfl⟩
    rw [Set.Finite.mem_toFinset, Function.mem_support, ← hterm_eq q]
    exact hbs'
  · intro q _; exact (hterm_eq q).symm

/-- The combined supercommutation and Koszul sorting sign for `(φ :: Λ₁) ++ [ψ]` matches
`bulkStarFamilySign θ t deg ψ φ Λ₁ P₁` when the total monomial is odd-squarefree and each block
carries its prescribed parity. -/
theorem bulkProd_sign_eq_bulkStarFamilySign
    {L J N : Type*} [AddCommGroup L] [LinearOrder J] [LinearOrder N]
    (θ : J → ℤ) (t : ℤ) (deg : N → ℕ) (i : N) (s : ZMod 2) (l_d : L)
    (ψ φ : L × (J →₀ ℕ)) (Λ₁ : List (L × (J →₀ ℕ))) (P₁ : N →₀ ℕ)
    (a : ℕ)
    (ha : (a : ZMod 2) = (deg i : ZMod 2) * s +
      s * ((bulkOddExp (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) P₁ : ℕ) : ZMod 2))
    (hsq : ∀ j, Odd (θ j) → (φ.2 + Λ₁.sum.2 + ψ.2) j ≤ 1)
    (hφ : ((bulkOddExp θ φ.2 : ℕ) : ZMod 2) = (t : ZMod 2) + (deg i : ZMod 2))
    (hψ : ((bulkOddExp θ ψ.2 : ℕ) : ZMod 2) = s)
    (hΛ : ((bulkOddExp θ Λ₁.sum.2 : ℕ) : ZMod 2) =
      ((bulkOddExp (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) P₁ : ℕ) : ZMod 2)) :
    ((-1 : ℂ) ^ a) *
      (bulkProdSign θ ((l_d, 0) + φ + Λ₁.sum) ψ : ℂ) *
      ((bulkKoszulSign θ (((φ :: Λ₁).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) =
    bulkStarFamilySign θ t deg ψ φ Λ₁ P₁ := by
  have h1 : (bulkProdSign θ ((l_d, 0) + φ + Λ₁.sum) ψ : ℂ) =
      (-1 : ℂ) ^ bulkCrossExp θ (φ.2 + Λ₁.sum.2) ψ.2 := by
    rw [bulkProdSign_eq]
    have hsnd : (((l_d, (0 : J →₀ ℕ)) + φ + Λ₁.sum).2) = φ.2 + Λ₁.sum.2 := by
      simp [Prod.snd_add]
    rw [hsnd]
    push_cast
    rfl
  have h2 : ((bulkKoszulSign θ (((φ :: Λ₁).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) =
      (-1 : ℂ) ^ bulkPairsExp θ (φ :: Λ₁) := bulkKoszulSign_blocks_eq θ (φ :: Λ₁)
  have h3 : bulkStarSignIn θ ψ φ Λ₁ =
      (-1 : ℂ) ^ (bulkCrossExp θ ψ.2 (φ.2 + Λ₁.sum.2) + bulkPairsExp θ (φ :: Λ₁)) := by
    rw [bulkStarSignIn_def, bulkKoszulSign_blocks_eq θ (ψ :: φ :: Λ₁)]
    have hsing1 : (-1 : ℂ) ^ bulkPairsExp θ [ψ] = 1 := by
      rw [← bulkKoszulSign_blocks_eq, List.flatMap_singleton, bulkKoszulSign_sort_get, Int.cast_one]
    have happ := bulkPairsExp_append θ [ψ] (φ :: Λ₁)
    rw [List.singleton_append, List.sum_singleton] at happ
    rw [happ, pow_add, pow_add, hsing1, one_mul, pow_add]
    have hsnd : (φ :: Λ₁).sum.2 = φ.2 + Λ₁.sum.2 := rfl
    rw [hsnd, mul_comm]
  let c : (J →₀ ℕ) → ℤ := fun m => if Odd t ∧ Odd (m.sum fun j n => (n : ℤ) * θ j) then -1 else 1
  have hc_pow : ∀ m : J →₀ ℕ, ((c m : ℤ) : ℂ) = (-1 : ℂ) ^ (if Odd t then bulkOddExp θ m else 0) := by
    intro m
    dsimp only [c]
    by_cases ht : Odd t
    · rw [ite_eq_left ht]
      by_cases hm : Odd (m.sum fun j n => (n : ℤ) * θ j)
      · rw [ite_eq_left ⟨ht, hm⟩]
        have hodd : Odd (bulkOddExp θ m) := by
          have hcz := bulkOddExp_cast_zmod2 θ m
          have h1z : ((m.sum fun j n => (n : ℤ) * θ j : ℤ) : ZMod 2) = 1 :=
            ZMod.intCast_eq_one_iff_odd.mpr hm
          rw [h1z] at hcz
          exact ZMod.natCast_eq_one_iff_odd.mp hcz.symm
        obtain ⟨k, hk⟩ := hodd
        rw [hk, pow_add, pow_mul]
        norm_num
      · rw [ite_eq_right (fun h => hm h.2)]
        have heven : Even (bulkOddExp θ m) := by
          rw [← Nat.not_odd_iff_even]
          intro hodd
          apply hm
          have hcz := bulkOddExp_cast_zmod2 θ m
          rw [ZMod.natCast_eq_one_iff_odd.mpr hodd] at hcz
          exact ZMod.intCast_eq_one_iff_odd.mp hcz
        obtain ⟨k, hk⟩ := heven
        rw [hk, pow_add]
        have : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
          rw [← mul_pow]; norm_num
        simpa using this.symm
    · rw [ite_eq_right ht, ite_eq_right (fun h => ht h.1)]
      simp
  have hc_list : ∀ l : List (L × (J →₀ ℕ)),
      (l.map fun y => ((c y.2 : ℤ) : ℂ)).prod =
        (-1 : ℂ) ^ (if Odd t then bulkOddExp θ l.sum.2 else 0) := by
    intro l
    induction l with
    | nil =>
      simp [bulkOddExp_def]
    | cons x xs ih =>
      simp only [List.map_cons, List.prod_cons, hc_pow x.2, ih]
      by_cases ht : Odd t
      · rw [ite_eq_left ht, ite_eq_left ht, ite_eq_left ht, ← pow_add]
        have : (x :: xs).sum.2 = x.2 + xs.sum.2 := rfl
        rw [this, bulkOddExp_add]
      · simp [ht]
  rw [bulkStarFamilySign_def, h1, h2, h3]
  change ((-1 : ℂ) ^ a) * ((-1 : ℂ) ^ bulkCrossExp θ (φ.2 + Λ₁.sum.2) ψ.2) *
      ((-1 : ℂ) ^ bulkPairsExp θ (φ :: Λ₁)) =
    ((-1 : ℂ) ^ (bulkCrossExp θ ψ.2 (φ.2 + Λ₁.sum.2) + bulkPairsExp θ (φ :: Λ₁))) *
      (((c ψ.2 : ℤ) : ℂ) * (Λ₁.map fun y => ((c y.2 : ℤ) : ℂ)).prod) *
      (-1 : ℂ) ^ (if Odd t then
        bulkOddExp (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) P₁ else 0)
  rw [hc_pow ψ.2, hc_list Λ₁]
  simp only [← pow_add]
  apply bulkNegOnePow_eq_of_cast_eq
  have hcross := bulkCrossExp_cast_add θ (φ.2 + Λ₁.sum.2) ψ.2
  have hdiag_nat : ((φ.2 + Λ₁.sum.2).sum fun j n =>
      if Odd (θ j) then n * ψ.2 j else 0) = 0 := by
    simp only [Finsupp.sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : Odd (θ j)
    · rw [ite_eq_left hj]
      have hle : (φ.2 + Λ₁.sum.2) j + ψ.2 j ≤ 1 := by
        simpa [Finsupp.add_apply] using hsq j hj
      rcases Nat.eq_zero_or_pos ((φ.2 + Λ₁.sum.2) j) with h0 | hpos
      · rw [h0, zero_mul]
      · have h0 : ψ.2 j = 0 := by omega
        rw [h0, mul_zero]
    · rw [ite_eq_right hj]
  rw [hdiag_nat, Nat.cast_zero, add_zero, bulkOddExp_add, Nat.cast_add, hφ, hΛ, hψ] at hcross
  have ht_mul : ∀ x : ZMod 2, (if Odd t then x else 0) = (t : ZMod 2) * x := by
    intro x
    by_cases ht : Odd t
    · rw [ite_eq_left ht, ZMod.intCast_eq_one_iff_odd.mpr ht, one_mul]
    · rw [ite_eq_right ht]
      have ht0 : (t : ZMod 2) = 0 := by
        rcases (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) (t : ZMod 2) with h0 | h1
        · exact h0
        · exact absurd (ZMod.intCast_eq_one_iff_odd.mp h1) ht
      rw [ht0, zero_mul]
  have htwo : ∀ x : ZMod 2, x + x = 0 := by decide
  push_cast
  rw [ha, ht_mul, ht_mul, ht_mul, hψ, hΛ]
  -- Now compare using `hcross` and `CharTwo`!
  have hcross' : ((bulkCrossExp θ (φ.2 + Λ₁.sum.2) ψ.2 : ℕ) : ZMod 2) =
      ((bulkCrossExp θ ψ.2 (φ.2 + Λ₁.sum.2) : ℕ) : ZMod 2) +
        ((t : ZMod 2) + (deg i : ZMod 2) +
          ((bulkOddExp (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) P₁ : ℕ) : ZMod 2)) * s := by
    have hsum := congrArg (· + ((bulkCrossExp θ ψ.2 (φ.2 + Λ₁.sum.2) : ℕ) : ZMod 2)) hcross
    have : ((bulkCrossExp θ (φ.2 + Λ₁.sum.2) ψ.2 : ℕ) : ZMod 2) +
        ((bulkCrossExp θ ψ.2 (φ.2 + Λ₁.sum.2) : ℕ) : ZMod 2) +
        ((bulkCrossExp θ ψ.2 (φ.2 + Λ₁.sum.2) : ℕ) : ZMod 2) =
        ((bulkCrossExp θ (φ.2 + Λ₁.sum.2) ψ.2 : ℕ) : ZMod 2) := by
      rw [add_assoc, htwo, add_zero]
    rw [this] at hsum
    rw [hsum, add_comm]
  rw [hcross']
  set O : ZMod 2 := ((bulkOddExp (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) P₁ : ℕ) : ZMod 2)
  set C : ZMod 2 := ((bulkCrossExp θ ψ.2 (φ.2 + Λ₁.sum.2) : ℕ) : ZMod 2)
  set P : ZMod 2 := ((bulkPairsExp θ (φ :: Λ₁) : ℕ) : ZMod 2)
  set D : ZMod 2 := (deg i : ZMod 2)
  set T : ZMod 2 := (t : ZMod 2)
  have h1' : (D * s + s * O + (C + (T + D + O) * s)) + P =
      (D * s + D * s) + (s * O + s * O) + (C + P + T * s) := by ring
  have h2' : C + P + (T * s + T * O) + T * O = (T * O + T * O) + (C + P + T * s) := by ring
  rw [h1', h2', htwo (D * s), htwo (s * O), htwo (T * O), zero_add, zero_add]

/-- The Koszul sign of sorting a bulk monomial in `J`-order and mapping by `enum : J ≃ I` equals
the Koszul sign of sorting its odd support in `I`-order and mapping by `enum.symm`. -/
theorem bulkKoszulSign_enum_eq
    {I J : Type*} [LinearOrder I] [LinearOrder J]
    (d : I → ℕ) (enum : J ≃ I) (θ : J → ℤ) (hθ : ∀ j, θ j = 2 - (d (enum j) : ℤ))
    (ν : ({a : I // Even (d a)} →₀ ℕ) × Finset {a : I // Odd (d a)}) :
    let m : J →₀ ℕ := ν.1.sum (fun n k => Finsupp.single (enum.symm n.val) k) +
      ∑ n ∈ ν.2, Finsupp.single (enum.symm n.val) 1
    bulkKoszulSign (fun b => (d b : ℤ)) (enum ∘ (m.toMultiset.sort (· ≤ ·)).get) =
      bulkKoszulSign θ ((ν.2.sort (· ≤ ·)).map (fun n => enum.symm n.val)).get := by
  intro m
  rw [bulkKoszulSign.eq_def, bulkKoszulSign.eq_def]
  congr 1
  let L₁ : List J := m.toMultiset.sort (· ≤ ·)
  let L₂ : List {a : I // Odd (d a)} := ν.2.sort (· ≤ ·)
  let target : Finset ({a : I // Odd (d a)} × {a : I // Odd (d a)}) :=
    (ν.2 ×ˢ ν.2).filter fun p => p.1.val < p.2.val ∧ enum.symm p.2.val < enum.symm p.1.val
  have hm_odd : ∀ x : {a : I // Odd (d a)}, m (enum.symm x.val) = if x ∈ ν.2 then 1 else 0 :=
    fun x => enumerationExponent_apply_odd d enum.symm ν x
  have hL1_count : ∀ j : J, L₁.count j = m j := by
    intro j
    dsimp only [L₁]
    rw [← Multiset.coe_count, Multiset.sort_eq, Finsupp.count_toMultiset]
  have hL1_sorted : L₁.Pairwise (· ≤ ·) := Multiset.pairwise_sort m.toMultiset (· ≤ ·)
  have hL2_sorted : L₂.Pairwise (· < ·) := by
    have hp := Finset.pairwise_sort ν.2 (· ≤ ·)
    have hnd := Finset.sort_nodup ν.2 (· ≤ ·)
    exact (List.Pairwise.and hp hnd).imp fun h => lt_of_le_of_ne h.1 h.2
  have hθodd : ∀ j : J, Odd (θ j) ↔ Odd (d (enum j)) := by
    intro j
    rw [hθ j, Int.odd_sub]
    have h2 : ¬ Odd (2 : ℤ) := by decide
    simp [h2, Int.even_natCast]
  have hcount_ge_two : ∀ (l : List J) (a b : Fin l.length), a ≠ b → l.get a = l.get b →
      2 ≤ l.count (l.get a) := by
    intro l
    induction l with
    | nil => intro a; exact Fin.elim0 a
    | cons x xs ih =>
      intro a b hne hab
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => exact absurd rfl hne
        | succ b' =>
          have hx : x = xs.get b' := by simpa using hab
          have hpos : 1 ≤ xs.count x := List.count_pos_iff.mpr (hx ▸ List.get_mem xs b')
          have hcnt : (x :: xs).count x = xs.count x + 1 := by simp
          simpa [hcnt] using Nat.add_le_add_right hpos 1
      | succ a' =>
        cases b using Fin.cases with
        | zero =>
          have hx : xs.get a' = x := by simpa using hab
          have hpos : 1 ≤ xs.count x := List.count_pos_iff.mpr (hx ▸ List.get_mem xs a')
          have hcnt : (x :: xs).count x = xs.count x + 1 := by simp
          change 2 ≤ (x :: xs).count (xs.get a')
          rw [hx, hcnt]
          omega
        | succ b' =>
          have hne' : a' ≠ b' := fun h => hne (congrArg Fin.succ h)
          have hab' : xs.get a' = xs.get b' := by simpa using hab
          have h2 := ih a' b' hne' hab'
          have hle : xs.count (xs.get a') ≤ (x :: xs).count (xs.get a') := by
            rw [List.count_cons]; omega
          exact le_trans h2 hle
  have hLHS : (∑ a : Fin L₁.length, ∑ b : Fin L₁.length,
      if a < b ∧ Odd ((d (enum (L₁.get a)) : ℤ)) ∧ Odd ((d (enum (L₁.get b)) : ℤ)) ∧
        enum (L₁.get b) < enum (L₁.get a) then 1 else 0) = target.card := by
    rw [← Finset.sum_product', ← Finset.card_filter]
    refine Finset.card_bij
      (fun p hp =>
        let h := (Finset.mem_filter.mp hp).2
        (⟨enum (L₁.get p.2), by simpa only [Int.odd_natCast] using h.2.2.1⟩,
         ⟨enum (L₁.get p.1), by simpa only [Int.odd_natCast] using h.2.1⟩)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hlt, hodd1, hodd2, henum_lt⟩ := (Finset.mem_filter.mp hp).2
      have ho1 : Odd (d (enum (L₁.get p.1))) := by simpa only [Int.odd_natCast] using hodd1
      have ho2 : Odd (d (enum (L₁.get p.2))) := by simpa only [Int.odd_natCast] using hodd2
      have hmem1 : (⟨enum (L₁.get p.1), ho1⟩ : {a : I // Odd (d a)}) ∈ ν.2 := by
        have hpos : 0 < m (L₁.get p.1) := by
          rw [← hL1_count]; exact List.count_pos_iff.mpr (List.get_mem L₁ p.1)
        have h1 := hm_odd ⟨enum (L₁.get p.1), ho1⟩
        rw [Equiv.symm_apply_apply] at h1
        rw [h1] at hpos
        by_contra hnot; rw [ite_eq_right hnot] at hpos; omega
      have hmem2 : (⟨enum (L₁.get p.2), ho2⟩ : {a : I // Odd (d a)}) ∈ ν.2 := by
        have hpos : 0 < m (L₁.get p.2) := by
          rw [← hL1_count]; exact List.count_pos_iff.mpr (List.get_mem L₁ p.2)
        have h2 := hm_odd ⟨enum (L₁.get p.2), ho2⟩
        rw [Equiv.symm_apply_apply] at h2
        rw [h2] at hpos
        by_contra hnot; rw [ite_eq_right hnot] at hpos; omega
      have hle : L₁.get p.1 ≤ L₁.get p.2 := List.pairwise_iff_get.mp hL1_sorted p.1 p.2 hlt
      have hne : L₁.get p.1 ≠ L₁.get p.2 := fun h => ne_of_lt henum_lt (congrArg enum h.symm)
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem2, hmem1⟩, henum_lt, ?_⟩
      dsimp only
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact lt_of_le_of_ne hle hne
    · intro p₁ hp₁ p₂ hp₂ heq
      have h2 := congrArg (fun q : {a : I // Odd (d a)} × {a : I // Odd (d a)} => enum.symm q.1.val) heq
      have h1 := congrArg (fun q : {a : I // Odd (d a)} × {a : I // Odd (d a)} => enum.symm q.2.val) heq
      dsimp only at h1 h2
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h1 h2
      have huniq : ∀ (a b : Fin L₁.length), Odd (d (enum (L₁.get a))) → L₁.get a = L₁.get b → a = b := by
        intro a b hodd hab
        by_contra hne
        have hm1 : L₁.count (L₁.get a) ≤ 1 := by
          rw [hL1_count]
          have := hm_odd ⟨enum (L₁.get a), hodd⟩
          rw [Equiv.symm_apply_apply] at this
          rw [this]; split_ifs <;> omega
        have hge2 := hcount_ge_two L₁ a b hne hab
        omega
      obtain ⟨-, hodd1, hodd2, -⟩ := (Finset.mem_filter.mp hp₁).2
      exact Prod.ext (huniq p₁.1 p₂.1 (by simpa only [Int.odd_natCast] using hodd1) h1)
        (huniq p₁.2 p₂.2 (by simpa only [Int.odd_natCast] using hodd2) h2)
    · intro q hq
      obtain ⟨hqprod, hltI, hltJ⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqprod
      have hmem1 : enum.symm q.1.val ∈ L₁ := by
        rw [← List.count_pos_iff, hL1_count, hm_odd q.1, ite_eq_left hq1]; omega
      have hmem2 : enum.symm q.2.val ∈ L₁ := by
        rw [← List.count_pos_iff, hL1_count, hm_odd q.2, ite_eq_left hq2]; omega
      obtain ⟨b, hb⟩ := List.mem_iff_get.mp hmem1
      obtain ⟨a, ha⟩ := List.mem_iff_get.mp hmem2
      have hab : a < b := by
        by_contra hnot
        have hba : b ≤ a := le_of_not_gt hnot
        rcases eq_or_lt_of_le hba with rfl | hlt_ba
        · exact ne_of_lt hltJ (ha.symm.trans hb)
        · have hle := List.pairwise_iff_get.mp hL1_sorted b a hlt_ba
          rw [ha, hb] at hle
          exact not_lt.mpr hle hltJ
      refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, ?_, ?_, ?_⟩, ?_⟩
      · rw [ha, Equiv.apply_symm_apply]; simpa only [Int.odd_natCast] using q.2.2
      · rw [hb, Equiv.apply_symm_apply]; simpa only [Int.odd_natCast] using q.1.2
      · rw [ha, hb, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hltI
      · exact Prod.ext (Subtype.ext (by dsimp only; rw [hb, Equiv.apply_symm_apply]))
          (Subtype.ext (by dsimp only; rw [ha, Equiv.apply_symm_apply]))
  have hRHS : (∑ a : Fin (L₂.map (fun n => enum.symm n.val)).length,
      ∑ b : Fin (L₂.map (fun n => enum.symm n.val)).length,
      if a < b ∧ Odd (θ ((L₂.map (fun n => enum.symm n.val)).get a)) ∧
        Odd (θ ((L₂.map (fun n => enum.symm n.val)).get b)) ∧
        (L₂.map (fun n => enum.symm n.val)).get b < (L₂.map (fun n => enum.symm n.val)).get a
      then 1 else 0) = target.card := by
    rw [← Finset.sum_product', ← Finset.card_filter]
    let eL : Fin (L₂.map (fun n => enum.symm n.val)).length ≃ Fin L₂.length :=
      finCongr (List.length_map _)
    refine Finset.card_bij
      (fun p _ => (L₂.get (eL p.1), L₂.get (eL p.2))) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hlt, -, -, hltJ⟩ := (Finset.mem_filter.mp hp).2
      have hlt' : eL p.1 < eL p.2 := hlt
      have hltI : L₂.get (eL p.1) < L₂.get (eL p.2) := List.pairwise_iff_get.mp hL2_sorted _ _ hlt'
      have hmem1 : L₂.get (eL p.1) ∈ ν.2 := (Finset.mem_sort (· ≤ ·)).mp (List.get_mem L₂ _)
      have hmem2 : L₂.get (eL p.2) ∈ ν.2 := (Finset.mem_sort (· ≤ ·)).mp (List.get_mem L₂ _)
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem1, hmem2⟩, hltI, ?_⟩
      simpa only [List.get_eq_getElem, List.getElem_map, eL, finCongr_apply, Fin.val_cast] using hltJ
    · intro p₁ _ p₂ _ heq
      have hnd := Finset.sort_nodup ν.2 (· ≤ ·)
      have h1 : eL p₁.1 = eL p₂.1 := (List.nodup_iff_injective_get.mp hnd) (Prod.mk.inj heq).1
      have h2 : eL p₁.2 = eL p₂.2 := (List.nodup_iff_injective_get.mp hnd) (Prod.mk.inj heq).2
      exact Prod.ext (eL.injective h1) (eL.injective h2)
    · intro q hq
      obtain ⟨hqprod, hltI, hltJ⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqprod
      obtain ⟨a, ha⟩ := List.mem_iff_get.mp ((Finset.mem_sort (· ≤ ·)).mpr hq1)
      obtain ⟨b, hb⟩ := List.mem_iff_get.mp ((Finset.mem_sort (· ≤ ·)).mpr hq2)
      have hab : a < b := by
        by_contra hnot
        have hba : b ≤ a := le_of_not_gt hnot
        rcases eq_or_lt_of_le hba with rfl | hlt_ba
        · exact ne_of_lt hltI (congrArg Subtype.val (ha.symm.trans hb))
        · have hlt2 := List.pairwise_iff_get.mp hL2_sorted b a hlt_ba
          rw [ha, hb] at hlt2
          exact not_lt.mpr (le_of_lt hlt2) hltI
      refine ⟨(eL.symm a, eL.symm b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, ?_, ?_, ?_⟩, ?_⟩
      · simp only [List.get_eq_getElem, List.getElem_map, hθodd, Equiv.apply_symm_apply]
        have ha' : L₂[(eL.symm a).val] = q.1 := by simpa [eL, List.get_eq_getElem] using ha
        rw [ha']; exact q.1.2
      · simp only [List.get_eq_getElem, List.getElem_map, hθodd, Equiv.apply_symm_apply]
        have hb' : L₂[(eL.symm b).val] = q.2 := by simpa [eL, List.get_eq_getElem] using hb
        rw [hb']; exact q.2.2
      · simp only [List.get_eq_getElem, List.getElem_map]
        have ha' : L₂[(eL.symm a).val] = q.1 := by simpa [eL, List.get_eq_getElem] using ha
        have hb' : L₂[(eL.symm b).val] = q.2 := by simpa [eL, List.get_eq_getElem] using hb
        rw [ha', hb']; exact hltJ
      · exact Prod.ext (by simpa [eL] using ha) (by simpa [eL] using hb)
  exact hLHS.trans hRHS.symm

end HodgeAtoms
