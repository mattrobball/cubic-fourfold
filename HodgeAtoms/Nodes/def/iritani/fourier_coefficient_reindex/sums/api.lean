module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
import all HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_reindex.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.fibre_pushforward_public.fibreSum
public import Mathlib.Algebra.BigOperators.Finprod

public section

namespace HodgeAtoms

/-- The zero family reindexes to the zero family. -/
theorem fourierCoefficientReindex_zero {D L M A : Type*} [AddCommMonoid A] (e : D → L) :
    FourierCoefficientReindex e (0 : D → M → A) (0 : L → M → A) := by
  intro l m
  refine ⟨Set.finite_empty.subset fun d hd => absurd hd.2 (by simp), ?_⟩
  show (0 : A) = SourceMapInjective.fibreSum e (fun d => (0 : D → M → A) d m) l
  rw [SourceMapInjective.fibreSum]
  exact (finsum_mem_eq_zero_of_forall_eq_zero fun d _ => by simp).symm

/-- Moving coefficients along one exponent map commutes with finite sums. -/
theorem fourierCoefficientReindex_sum {ι : Type} {D L M A : Type*} [AddCommMonoid A] (e : D → L)
    (s : Finset ι) (v : ι → D → M → A) (out : ι → L → M → A)
    (h : ∀ i ∈ s, FourierCoefficientReindex e (v i) (out i)) :
    FourierCoefficientReindex e (∑ i ∈ s, v i) (∑ i ∈ s, out i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using fourierCoefficientReindex_zero (M := M) (A := A) e
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact fourierCoefficientReindex_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Only the values of the exponent map on the support of the family matter. -/
theorem fourierCoefficientReindex_congr_map {D L M A : Type*} [AddCommMonoid A] {e e' : D → L}
    {v : D → M → A} {out : L → M → A} (hee : ∀ d m, v d m ≠ 0 → e d = e' d)
    (h : FourierCoefficientReindex e v out) : FourierCoefficientReindex e' v out := by
  intro l m
  refine ⟨(h l m).1.subset fun d hd => ⟨(hee d m hd.2).trans hd.1, hd.2⟩, (h l m).2.trans ?_⟩
  rw [SourceMapInjective.fibreSum, SourceMapInjective.fibreSum]
  refine finsum_mem_inter_support_eq _ _ _ (Set.ext fun d => ?_)
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(hee d m h2).symm.trans h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(hee d m h2).trans h1, h2⟩

/-- Reindexing along a composition of exponent maps agrees with successive reindexing
when the second map is injective. -/
theorem fourierCoefficientReindex_comp_of_injective {D L L' M A : Type*} [AddCommMonoid A]
    (e₁ : D → L) (e₂ : L → L') (hinj : Function.Injective e₂)
    (v : D → M → A) (o₁ : L → M → A) (o₂ : L' → M → A)
    (h₁ : FourierCoefficientReindex e₁ v o₁) (h₂ : FourierCoefficientReindex e₂ o₁ o₂) :
    FourierCoefficientReindex (e₂ ∘ e₁) v o₂ := by
  have hf₁ : ∀ l m, {d : D | e₁ d = l ∧ v d m ≠ 0}.Finite :=
    fun l m => (h₁ l m).1
  have ho₁ : ∀ l m, o₁ l m = SourceMapInjective.fibreSum e₁ (fun d => v d m) l :=
    fun l m => (h₁ l m).2
  refine fun l m => ⟨?_, ?_⟩
  · by_cases hl : ∃ l₀, e₂ l₀ = l
    · obtain ⟨l₀, rfl⟩ := hl
      refine (hf₁ l₀ m).subset fun d hd => ⟨hinj.eq_iff.mp hd.1, hd.2⟩
    · refine Set.finite_empty.subset fun d hd => absurd ⟨e₁ d, hd.1⟩ hl
  · by_cases hl : ∃ l₀, e₂ l₀ = l
    · obtain ⟨l₀, rfl⟩ := hl
      rw [fourierCoefficientReindex_apply_of_injective h₂ hinj l₀ m, ho₁ l₀ m]
      simp only [SourceMapInjective.fibreSum]
      exact finsum_mem_congr (Set.ext fun d => hinj.eq_iff.symm) (fun d _ => rfl)
    · have h0 : SourceMapInjective.fibreSum (e₂ ∘ e₁) (fun d => v d m) l = 0 := by
        rw [SourceMapInjective.fibreSum]
        exact finsum_mem_eq_zero_of_forall_eq_zero fun d hd => absurd ⟨e₁ d, hd⟩ hl
      rw [h0]
      exact fourierCoefficientReindex_eq_zero h₂ l m fun l' hl' => absurd ⟨l', hl'⟩ hl

end HodgeAtoms
