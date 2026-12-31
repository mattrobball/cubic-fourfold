module

public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.fibre_pushforward_public.fibreSum
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Set.Defs
import all HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
import Mathlib.Algebra.BigOperators.Finprod

public noncomputable section

namespace HodgeAtoms

/-- When the reindexing map `exponent` is injective, `FourierCoefficientReindex` evaluates directly
at `exponent d` to `v d m`. -/
theorem fourierCoefficientReindex_apply_of_injective {D L M A : Type*} [AddCommMonoid A]
    {exponent : D → L} {v : D → M → A} {out : L → M → A}
    (h : FourierCoefficientReindex exponent v out)
    (hinj : Function.Injective exponent) (d : D) (m : M) :
    out (exponent d) m = v d m := by
  have hval := (h (exponent d) m).2
  rw [hval, SourceMapInjective.fibreSum]
  have hset : {β : D | exponent β = exponent d} = {d} := by
    ext β
    simp [hinj.eq_iff]
  rw [hset]
  simp

/-- A reindexed coefficient vanishes when every source coefficient over it vanishes. -/
theorem fourierCoefficientReindex_eq_zero {D L M A : Type*} [AddCommMonoid A]
    {exponent : D → L} {v : D → M → A} {out : L → M → A}
    (h : FourierCoefficientReindex exponent v out) (l : L) (m : M)
    (hz : ∀ d, exponent d = l → v d m = 0) : out l m = 0 := by
  rw [(h l m).2, SourceMapInjective.fibreSum]
  exact finsum_mem_eq_zero_of_forall_eq_zero hz

open scoped Classical in
/-- Reindexing along the inclusion `l ↦ (l, 0)` always exists: the reindexed
family is the original family at second coordinate zero and zero elsewhere. -/
theorem fourierCoefficientReindex_exists_inclusion {L M A : Type*} [AddCommMonoid A]
    (c : L → M → A) :
    ∃ out : (L × ℤ) → M → A,
      FourierCoefficientReindex (fun l => (l, 0)) c out ∧
      (∀ l m, out (l, 0) m = c l m) ∧
      ∀ l k m, k ≠ 0 → out (l, k) m = 0 := by
  refine ⟨fun x m => if h : x.2 = 0 then c x.1 m else 0, ?_, ?_, ?_⟩
  · intro x m
    refine ⟨?_, ?_⟩
    · by_cases hx : x.2 = 0
      · refine Set.Finite.subset (Set.finite_singleton x.1) ?_
        intro d hd
        rw [Set.mem_singleton_iff]
        exact congrArg Prod.fst hd.1
      · refine Set.Finite.subset Set.finite_empty ?_
        intro d hd
        exfalso
        apply hx
        have hsnd := congrArg Prod.snd hd.1
        simpa using hsnd.symm
    · by_cases hx : x.2 = 0
      · dsimp only
        rw [dif_pos hx, SourceMapInjective.fibreSum, finsum_mem_def]
        have hx_eq : x = (x.1, 0) := Prod.ext rfl hx
        have hmem : x.1 ∈ {β : L | (β, 0) = x} := by
          show (x.1, 0) = x
          rw [hx_eq]
        rw [finsum_eq_single _ x.1 (by
          intro β hβ
          apply Set.indicator_of_notMem
          intro hmemβ
          apply hβ
          rw [hx_eq] at hmemβ
          exact congrArg Prod.fst hmemβ), Set.indicator_of_mem hmem]
      · dsimp only
        rw [dif_neg hx, SourceMapInjective.fibreSum, finsum_mem_def]
        symm
        apply finsum_eq_zero_of_forall_eq_zero
        intro β
        by_cases hβ : β ∈ {β : L | (β, 0) = x}
        · exfalso
          apply hx
          have hsnd := congrArg Prod.snd hβ
          simpa using hsnd.symm
        · exact Set.indicator_of_notMem hβ _
  · intro l m
    dsimp only
    rw [dif_pos rfl]
  · intro l k m hk
    dsimp only
    rw [dif_neg hk]

/-- The fibre of a reindexed family over one target is finite on the support. -/
theorem fourierCoefficientReindex_fibre_finite {D L M A : Type*} [AddCommMonoid A]
    {exponent : D → L} {v : D → M → A} {out : L → M → A}
    (h : FourierCoefficientReindex exponent v out) (l : L) (m : M) :
    {d : D | exponent d = l ∧ v d m ≠ 0}.Finite :=
  (h l m).1

/-- A reindexed family is the fibre sum of the original family. -/
theorem fourierCoefficientReindex_eq_fibreSum {D L M A : Type*} [AddCommMonoid A]
    {exponent : D → L} {v : D → M → A} {out : L → M → A}
    (h : FourierCoefficientReindex exponent v out) (l : L) (m : M) :
    out l m = SourceMapInjective.fibreSum exponent (fun d => v d m) l :=
  (h l m).2

/-- A reindexing exists whenever every fibre is finite on the support: take the fibre sum. -/
theorem fourierCoefficientReindex_exists_of_fibre_finite {D L M A : Type*} [AddCommMonoid A]
    {exponent : D → L} {v : D → M → A}
    (hfin : ∀ l m, {d : D | exponent d = l ∧ v d m ≠ 0}.Finite) :
    ∃ out : L → M → A, FourierCoefficientReindex exponent v out :=
  ⟨fun l m => SourceMapInjective.fibreSum exponent (fun d => v d m) l,
    fun l m => ⟨hfin l m, rfl⟩⟩

/-- A reindexing is unique: two reindexings of one family by one map agree everywhere. -/
theorem fourierCoefficientReindex_unique {D L M A : Type*} [AddCommMonoid A]
    {exponent : D → L} {v : D → M → A} {out₁ out₂ : L → M → A}
    (h₁ : FourierCoefficientReindex exponent v out₁)
    (h₂ : FourierCoefficientReindex exponent v out₂) : out₁ = out₂ := by
  funext l m
  rw [(h₁ l m).2, (h₂ l m).2]

/-- Reindexing is subtractive in both the source and target families, when
every fibre of the exponent map is finite. -/
theorem fourierCoefficientReindex_sub {D L M A : Type*} [AddCommGroup A]
    {exponent : D → L} {v v' : D → M → A} {out out' : L → M → A}
    (hfib : ∀ x, {d | exponent d = x}.Finite)
    (h : FourierCoefficientReindex exponent v out)
    (h' : FourierCoefficientReindex exponent v' out') :
    FourierCoefficientReindex exponent (fun d m => v' d m - v d m)
      (fun x m => out' x m - out x m) := by
  intro x m
  obtain ⟨hfin, hout⟩ := h x m
  obtain ⟨hfin', hout'⟩ := h' x m
  refine ⟨?_, ?_⟩
  · refine (hfin.union hfin').subset ?_
    intro d hd
    by_cases hv' : v' d m = 0
    · refine Set.mem_union_left _ ⟨hd.1, fun hv0 => hd.2 ?_⟩
      show v' d m - v d m = 0
      rw [hv', hv0, sub_self]
    · exact Set.mem_union_right _ ⟨hd.1, hv'⟩
  · show out' x m - out x m =
      SourceMapInjective.fibreSum exponent (fun d => v' d m - v d m) x
    rw [hout', hout]
    exact (finsum_mem_sub_distrib (fun d => v' d m) (fun d => v d m) (hfib x)).symm

/-- The difference of two reindexings is a reindexing of the difference, from support finiteness alone. -/
theorem fourierCoefficientReindex_sub_support {D L M A : Type*} [AddCommGroup A]
    {exponent : D → L} {v₁ v₂ : D → M → A} {out₁ out₂ : L → M → A}
    (h₁ : FourierCoefficientReindex exponent v₁ out₁)
    (h₂ : FourierCoefficientReindex exponent v₂ out₂) :
    FourierCoefficientReindex exponent (v₁ - v₂) (out₁ - out₂) := by
  classical
  intro l m
  have hfin₁ : Function.HasFiniteSupport
      (Set.indicator {d : D | exponent d = l} (fun d => v₁ d m)) := by
    refine Set.Finite.subset (h₁ l m).1 ?_
    intro d hd
    rw [Function.mem_support] at hd
    by_cases hdl : exponent d = l
    · rw [Set.indicator_of_mem hdl] at hd
      exact ⟨hdl, hd⟩
    · rw [Set.indicator_of_notMem hdl] at hd
      exact absurd hd (by simp)
  have hfin₂ : Function.HasFiniteSupport
      (Set.indicator {d : D | exponent d = l} (fun d => v₂ d m)) := by
    refine Set.Finite.subset (h₂ l m).1 ?_
    intro d hd
    rw [Function.mem_support] at hd
    by_cases hdl : exponent d = l
    · rw [Set.indicator_of_mem hdl] at hd
      exact ⟨hdl, hd⟩
    · rw [Set.indicator_of_notMem hdl] at hd
      exact absurd hd (by simp)
  refine ⟨Set.Finite.subset ((h₁ l m).1.union (h₂ l m).1) ?_, ?_⟩
  · intro d hd
    obtain ⟨hdl, hdne⟩ := hd
    rw [Pi.sub_apply, Pi.sub_apply] at hdne
    by_cases hv1 : v₁ d m = 0
    · exact Set.mem_union_right _ ⟨hdl, fun h0 => hdne (by rw [hv1, h0, sub_self])⟩
    · exact Set.mem_union_left _ ⟨hdl, hv1⟩
  · show (out₁ - out₂) l m =
      SourceMapInjective.fibreSum exponent (fun d => (v₁ - v₂) d m) l
    simp only [Pi.sub_apply]
    rw [(h₁ l m).2, (h₂ l m).2, SourceMapInjective.fibreSum,
      SourceMapInjective.fibreSum, SourceMapInjective.fibreSum, finsum_mem_def,
      finsum_mem_def, finsum_mem_def]
    rw [← finsum_sub_distrib hfin₁ hfin₂]
    apply finsum_congr
    intro d
    by_cases hdl : exponent d = l
    · have hmem : d ∈ {d : D | exponent d = l} := hdl
      simp only [Set.indicator_of_mem hmem, Pi.sub_apply]
    · have hmem : d ∉ {d : D | exponent d = l} := hdl
      simp only [Set.indicator_of_notMem hmem, Pi.sub_apply, sub_self]

end HodgeAtoms
