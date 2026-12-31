module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.reindex
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.api
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_reindex.api
import Mathlib.Algebra.BigOperators.Finprod
import TauCeti.Algebra.BigOperators.Finprod

/-!
The chamber scalar action of a scalar supported at the second coordinate zero, after reindexing
along an additive injection, is the scalar action of the reindexed scalar on the reindexed input.
-/

public section

namespace HodgeAtoms

/-- If `out` is the chamber scalar action of `cT` on `v`, where `cT` is the inclusion of `c`
into `L × ℤ`, and `v`, `out` are supported at the second coordinate zero, then reindexing `out`
along `l ↦ sub l.1` gives the scalar action of the reindexing `cL` of `c` along `sub` on any
reindexing of `v` along `l ↦ sub l.1`. -/
theorem fourierChamberScalarAction_reindex_sub
    {L J H : Type} [AddCommGroup L] [LinearOrder J] [Ring H] [Algebra ℂ H]
    (sub : L →+ L × ℤ) (hsub : Function.Injective sub) (bulk : J → ℤ)
    {c : L → (J →₀ ℕ) → Polynomial ℂ}
    {cT cL : L × ℤ → (J →₀ ℕ) → Polynomial ℂ}
    {v out : L × ℤ → (J →₀ ℕ) → Polynomial H}
    (hcT : FourierCoefficientReindex (fun l : L => (l, (0 : ℤ))) c cT)
    (hcL : FourierCoefficientReindex sub c cL)
    (hact : FourierChamberScalarAction bulk cT v out)
    (hv0 : ∀ (l : L) (k : ℤ) (m : J →₀ ℕ), k ≠ 0 → v (l, k) m = 0)
    (ho0 : ∀ (l : L) (k : ℤ) (m : J →₀ ℕ), k ≠ 0 → out (l, k) m = 0)
    {a : L × ℤ → (J →₀ ℕ) → Polynomial H}
    (ha : FourierCoefficientReindex (fun l : L × ℤ => sub l.1) v a) :
    ∃ aOut : L × ℤ → (J →₀ ℕ) → Polynomial H,
      FourierCoefficientReindex (fun l : L × ℤ => sub l.1) out aOut ∧
      FourierChamberScalarAction bulk cL a aOut := by
  classical
  have hincl : Function.Injective (fun l : L => (l, (0 : ℤ))) :=
    fun a b h => congrArg Prod.fst h
  have hcT_val : ∀ (l : L) (m : J →₀ ℕ), cT (l, 0) m = c l m :=
    fun l m => fourierCoefficientReindex_apply_of_injective hcT hincl l m
  have hcT_supp : ∀ (x : L × ℤ) (m : J →₀ ℕ), x.2 ≠ 0 → cT x m = 0 := by
    intro x m hx
    apply fourierCoefficientReindex_eq_zero hcT
    intro d hd
    exfalso
    apply hx
    have := congrArg Prod.snd hd
    simpa using this.symm
  let v0 : L → (J →₀ ℕ) → Polynomial H := fun l m => v (l, 0) m
  let out0 : L → (J →₀ ℕ) → Polynomial H := fun l m => out (l, 0) m
  let ΦL (p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) :
      ((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ)) :=
    (((p.1.1, (0 : ℤ)), p.1.2), ((p.2.1, (0 : ℤ)), p.2.2))
  let ΨL (q : ((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ))) :
      (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) :=
    ((q.1.1.1, q.1.2), (q.2.1.1, q.2.2))
  have hΦLinj : Function.Injective ΦL := by
    intro p q h
    apply Prod.ext
    · apply Prod.ext
      · exact congrArg (fun t => t.1.1.1) h
      · exact congrArg (fun t => t.1.2) h
    · apply Prod.ext
      · exact congrArg (fun t => t.2.1.1) h
      · exact congrArg (fun t => t.2.2) h
  have hΨΦ : ∀ p, ΨL (ΦL p) = p := by
    rintro ⟨⟨a, m1⟩, ⟨b, m2⟩⟩
    rfl
  -- A source term has second coordinates zero in the lattice part, so only image terms survive.
  have hrange : ∀ (l : L) (m : J →₀ ℕ) (q : ((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ))),
      q ∉ Set.range ΦL →
        (@ite (Polynomial H)
          (q.1.1 + q.2.1 = (l, 0) ∧ q.1.2 + q.2.2 = m ∧
            (∀ j, Odd (bulk j) → m j ≤ 1))
          (@instDecidableAnd _
            (q.1.2 + q.2.2 = m ∧ (∀ j, Odd (bulk j) → m j ≤ 1))
            (Classical.propDecidable _)
            (inferInstance : Decidable (q.1.2 + q.2.2 = m ∧
              (∀ j, Odd (bulk j) → m j ≤ 1))))
          (bulkKoszulSign bulk (q.1.2.toMultiset.sort ++ q.2.2.toMultiset.sort).get •
            ((cT q.1.1 q.1.2).map (algebraMap ℂ H) * v q.2.1 q.2.2))
          0) = 0 := by
    intro l m q hq
    by_contra hne
    split_ifs at hne with hcond
    · have hcne : cT q.1.1 q.1.2 ≠ 0 := by
        intro h0
        apply hne
        rw [h0, Polynomial.map_zero, zero_mul, smul_zero]
      have hvne : v q.2.1 q.2.2 ≠ 0 := by
        intro h0
        apply hne
        rw [h0, mul_zero, smul_zero]
      rcases q with ⟨⟨⟨l1, k1⟩, m1⟩, ⟨⟨l2, k2⟩, m2⟩⟩
      have hk1 : k1 = 0 := by
        by_contra hk
        exact hcne (hcT_supp (l1, k1) m1 hk)
      have hk2 : k2 = 0 := by
        by_contra hk
        exact hvne (hv0 l2 k2 m2 hk)
      subst hk1 hk2
      apply hq
      refine ⟨((l1, m1), (l2, m2)), ?_⟩
      simp [ΦL]
    · exact absurd rfl hne
  -- The restricted scalar action on `L`.
  have hact0 : FourierChamberScalarAction bulk c v0 out0 := by
    refine fourierChamberScalarAction_of_spec bulk c v0 out0 ?_
    intro l m
    have hspec := fourierChamberScalarAction_spec bulk cT v out hact (l, 0) m
    constructor
    · refine (hspec.1.image ΨL).subset ?_
      intro p hp
      rw [Function.mem_support] at hp
      refine ⟨ΦL p, ?_, hΨΦ p⟩
      rw [Function.mem_support]
      intro h0
      apply hp
      by_cases hcond : p.1.1 + p.2.1 = l ∧ p.1.2 + p.2.2 = m ∧
          (∀ j, Odd (bulk j) → m j ≤ 1)
      · have hcond' : (p.1.1, (0 : ℤ)) + (p.2.1, (0 : ℤ)) = (l, 0) ∧
            p.1.2 + p.2.2 = m ∧ (∀ j, Odd (bulk j) → m j ≤ 1) := by
          refine ⟨?_, hcond.2.1, hcond.2.2⟩
          rw [Prod.mk_add_mk, hcond.1]
          exact Prod.ext rfl (by simp)
        rw [ite_eq_left hcond]
        dsimp only [ΦL] at h0
        split_ifs at h0 with hsrc
        · rw [hcT_val] at h0
          simpa [v0] using h0
        · exact absurd hcond' hsrc
      · exact ite_eq_right hcond
    · calc out0 l m = out (l, 0) m := rfl
        _ = _ := hspec.2
        _ = _ := by
          rw [← TauCeti.finsum_comp_eq_of_injective hΦLinj _ (hrange l m)]
          refine finsum_congr fun p => ?_
          by_cases hcond : p.1.1 + p.2.1 = l ∧ p.1.2 + p.2.2 = m ∧
              (∀ j, Odd (bulk j) → m j ≤ 1)
          · have hcond' : (p.1.1, (0 : ℤ)) + (p.2.1, (0 : ℤ)) = (l, 0) ∧
                p.1.2 + p.2.2 = m ∧ (∀ j, Odd (bulk j) → m j ≤ 1) := by
              refine ⟨?_, hcond.2.1, hcond.2.2⟩
              rw [Prod.mk_add_mk, hcond.1]
              exact Prod.ext rfl (by simp)
            dsimp only [ΦL]
            rw [ite_eq_left hcond', ite_eq_left hcond]
            rw [hcT_val]
          · have hcond' : ¬ ((p.1.1, (0 : ℤ)) + (p.2.1, (0 : ℤ)) = (l, 0) ∧
                p.1.2 + p.2.2 = m ∧ (∀ j, Odd (bulk j) → m j ≤ 1)) := by
              intro hc
              apply hcond
              refine ⟨?_, hc.2.1, hc.2.2⟩
              have hfst := congrArg Prod.fst hc.1
              simpa using hfst
            dsimp only [ΦL]
            rw [ite_eq_right hcond', ite_eq_right hcond]
  -- Reindexing along `sub` and along `x ↦ sub x.1` agree on families supported at second zero.
  have hconv : ∀ (w : L × ℤ → (J →₀ ℕ) → Polynomial H)
      (a' : L × ℤ → (J →₀ ℕ) → Polynomial H),
      (∀ l k m, k ≠ 0 → w (l, k) m = 0) →
      (FourierCoefficientReindex sub (fun l => w (l, 0)) a' ↔
        FourierCoefficientReindex (fun x : L × ℤ => sub x.1) w a') := by
    intro w a' hw
    have hleft0 : ∀ (l0 : L) (m : J →₀ ℕ),
        SourceMapInjective.fibreSum sub (fun l => w (l, 0) m) (sub l0) = w (l0, 0) m := by
      intro l0 m
      rw [SourceMapInjective.fibreSum, finsum_mem_def]
      have hmem : l0 ∈ {β : L | sub β = sub l0} := by simp
      rw [finsum_eq_single _ l0 (by
        intro β hβ
        apply Set.indicator_of_notMem
        intro hmemβ
        exact hβ (hsub hmemβ)), Set.indicator_of_mem hmem]
    have hright0 : ∀ (l0 : L) (m : J →₀ ℕ),
        SourceMapInjective.fibreSum (fun x : L × ℤ => sub x.1) (fun x => w x m)
            (sub l0) = w (l0, 0) m := by
      intro l0 m
      rw [SourceMapInjective.fibreSum, finsum_mem_def]
      have hmem : ((l0, (0 : ℤ)) : L × ℤ) ∈ {x : L × ℤ | sub x.1 = sub l0} := by simp
      rw [finsum_eq_single _ (l0, 0) (by
        rintro ⟨l, k⟩ hx
        by_cases hlk : sub l = sub l0
        · have hl : l = l0 := hsub hlk
          have hk : k ≠ 0 := by
            intro hk0
            exact hx (Prod.ext hl hk0)
          rw [Set.indicator_of_mem
              (show (l, k) ∈ {x : L × ℤ | sub x.1 = sub l0} from hlk),
            hw l k m hk]
        · apply Set.indicator_of_notMem
          intro hmemx
          exact hlk hmemx), Set.indicator_of_mem hmem]
    have hleftZ : ∀ (p : L × ℤ) (m : J →₀ ℕ), (∀ l, sub l ≠ p) →
        SourceMapInjective.fibreSum sub (fun l => w (l, 0) m) p = 0 := by
      intro p m hp
      rw [SourceMapInjective.fibreSum, finsum_mem_def]
      apply finsum_eq_zero_of_forall_eq_zero
      intro l
      apply Set.indicator_of_notMem
      intro hmem
      exact hp l hmem
    have hrightZ : ∀ (p : L × ℤ) (m : J →₀ ℕ), (∀ l, sub l ≠ p) →
        SourceMapInjective.fibreSum (fun x : L × ℤ => sub x.1) (fun x => w x m) p = 0 := by
      intro p m hp
      rw [SourceMapInjective.fibreSum, finsum_mem_def]
      apply finsum_eq_zero_of_forall_eq_zero
      intro x
      apply Set.indicator_of_notMem
      intro hmem
      exact hp x.1 hmem
    have hfinQ : ∀ p m,
        {x : L × ℤ | (fun x : L × ℤ => sub x.1) x = p ∧ w x m ≠ 0}.Finite := by
      intro p m
      by_cases hp : ∃ l0, sub l0 = p
      · obtain ⟨l0, rfl⟩ := hp
        refine Set.Finite.subset (Set.finite_singleton ((l0, (0 : ℤ)))) ?_
        rintro ⟨l, k⟩ ⟨hlk, hne⟩
        have hl : l = l0 := hsub hlk
        have hk : k = 0 := by
          by_contra hk0
          exact hne (by rw [hl]; exact hw l0 k m hk0)
        rw [Set.mem_singleton_iff]
        exact Prod.ext hl hk
      · refine Set.Finite.subset Set.finite_empty ?_
        rintro ⟨l, k⟩ ⟨hlk, -⟩
        exact hp ⟨l, hlk⟩
    have hfinSub : ∀ p m,
        {l : L | sub l = p ∧ w (l, 0) m ≠ 0}.Finite := by
      intro p m
      by_cases hp : ∃ l0, sub l0 = p
      · obtain ⟨l0, rfl⟩ := hp
        refine Set.Finite.subset (Set.finite_singleton l0) ?_
        rintro l ⟨hlk, -⟩
        rw [Set.mem_singleton_iff]
        exact hsub hlk
      · refine Set.Finite.subset Set.finite_empty ?_
        rintro l ⟨hlk, -⟩
        exact hp ⟨l, hlk⟩
    constructor
    · intro h
      obtain ⟨b, hb⟩ := fourierCoefficientReindex_exists_of_fibre_finite
        (exponent := fun x : L × ℤ => sub x.1) (v := w) hfinQ
      have hab : a' = b := by
        funext p m
        rw [fourierCoefficientReindex_out_eq h p m, fourierCoefficientReindex_out_eq hb p m]
        by_cases hp : ∃ l0, sub l0 = p
        · obtain ⟨l0, rfl⟩ := hp
          rw [hleft0 l0 m, hright0 l0 m]
        · have hp' : ∀ l, sub l ≠ p := fun l hl => hp ⟨l, hl⟩
          rw [hleftZ p m hp', hrightZ p m hp']
      rw [hab]
      exact hb
    · intro h
      obtain ⟨b, hb⟩ := fourierCoefficientReindex_exists_of_fibre_finite
        (exponent := sub) (v := fun l => w (l, 0)) hfinSub
      have hab : a' = b := by
        funext p m
        rw [fourierCoefficientReindex_out_eq h p m, fourierCoefficientReindex_out_eq hb p m]
        by_cases hp : ∃ l0, sub l0 = p
        · obtain ⟨l0, rfl⟩ := hp
          rw [hright0 l0 m, hleft0 l0 m]
        · have hp' : ∀ l, sub l ≠ p := fun l hl => hp ⟨l, hl⟩
          rw [hrightZ p m hp', hleftZ p m hp']
      rw [hab]
      exact hb
  have ha' : FourierCoefficientReindex sub (fun l => v (l, 0)) a :=
    (hconv v a hv0).mpr ha
  obtain ⟨aOut, haOut_sub⟩ :=
    fourierCoefficientReindex_exists_of_injective hsub out0
  have hactL : FourierChamberScalarAction bulk cL a aOut :=
    fourierChamberScalarAction_reindex bulk sub sub sub hsub hsub hsub
      (fun x y => (sub.map_add x y).symm) c cL v0 out0 a aOut
      hact0 hcL ha' haOut_sub
  have haOut_q : FourierCoefficientReindex (fun l : L × ℤ => sub l.1) out aOut :=
    (hconv out aOut ho0).mp haOut_sub
  exact ⟨aOut, haOut_q, hactL⟩

end HodgeAtoms
