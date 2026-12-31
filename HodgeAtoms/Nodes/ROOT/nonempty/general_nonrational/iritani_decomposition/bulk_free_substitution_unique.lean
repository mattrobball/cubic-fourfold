module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_unique_actual_t2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_unique_canonical_adjoin_dense
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_unique_actual_dense_of_canonical

public section

namespace HodgeAtoms

open BlowupCoefficientRings

@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_unique.0.HodgeAtoms.bulkFreeSubstitutionActualAdjoinDense"]
private theorem bulkFreeSubstitutionActualAdjoinDense
    {T : Type} [Ring T] [Algebra ℂ T] {τ : TopologicalSpace T}
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (degA : ℤ) (hdegA : degA < 0)
    (laur : LaurentGradedCompletionData ℂ 2 degA)
    (hlaur : laur = laurentGradedCompletion ℂ 2 (by decide) degA hdegA)
    (degC : C →+ ℤ) (wt : C →+ ℝ) (hwt : ∀ c, 0 ≤ wt c)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d)
    (hdata : data = @coneBulkGradedCompletion ℂ inferInstance
      laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
      laur.2.2.2.2.2.1 laur.2.2.2.2.2.2.1
      laur.2.2.2.2.2.2.2.2.1 C inferInstance degC wt hwt d)
    (s : laur.1 → T)
    (hcoords : LaurentConeBulkCoordinatesOn degA laur C degC wt d data
      (AlgCat.of ℂ T) τ z a Q b)
    (hscalar : HEq s (laurentConeBulkScalar degA laur C degC wt d data)) :
    T2Space T ∧
      Dense (Algebra.adjoin ℂ (Set.range s ∪ ({z} ∪ (Set.range Q ∪ Set.range b))) : Set T) := by
  letI : TopologicalSpace T := τ
  have hA : (degreewiseBulkCoordinateCompletion data.quotData : AlgCat ℂ) =
      AlgCat.of ℂ T := hcoords.1
  have hτ : HEq ‹TopologicalSpace T›
      (degreewiseCompletionTopology data.quotData) := hcoords.2.1
  have hT2 : T2Space T :=
    bulkFreeSubstitutionActualT2 data.quotData hA hτ
  have hcanonicalDense :=
    bulkFreeSubstitutionCanonicalAdjoinDense degA laur degC wt data
  have hdense := bulkFreeSubstitutionActualDenseOfCanonical
    degA laur degC wt data s hcoords hscalar hcanonicalDense
  exact ⟨hT2, hdense⟩

/-- On an algebra with coefficient operators `ops` (whose field `actual` makes it the degreewise
completed Laurent cone-and-bulk algebra with its topology and coordinates), a substitution of the
bulk coordinates only is determined by the images of the `b_k`: two maps `σ₁`, `σ₂` that are both
bulk-free substitutions with images `b'` are equal. -/
@[blueprint "bulk_free_substitution_unique"]
theorem isBulkFreeSubstitution_unique {T : Type} [Ring T] [Algebra ℂ T] [TopologicalSpace T]
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b) {σ₁ σ₂ : T →ₐ[ℂ] T}
    {b' : {k : ℕ // 0 < k} → T}
    (h₁ : IsBulkFreeSubstitution ops σ₁ b') (h₂ : IsBulkFreeSubstitution ops σ₂ b') :
    σ₁ = σ₂ := by
  rcases ops.actual with
    ⟨degA, hdegA, laur, hlaur, degC, wt, hwt, data, hdata, s, c, hc,
      hcoords, hscalar, hreflect, hparity, hzEuler, hbulkDerivative, hcurve⟩
  obtain ⟨hT2, hdense⟩ := bulkFreeSubstitutionActualAdjoinDense
    degA hdegA laur hlaur degC wt hwt data hdata s hcoords hscalar
  rcases h₁ with ⟨h₁cone, h₁derivative⟩
  rcases h₂ with ⟨h₂cone, h₂derivative⟩
  rcases h₁cone with ⟨h₁continuous, h₁z, h₁a, h₁Q, h₁b⟩
  rcases h₂cone with ⟨h₂continuous, h₂z, h₂a, h₂Q, h₂b⟩
  letI : T2Space T := hT2
  have hEq : Set.EqOn σ₁ σ₂
      (Algebra.adjoin ℂ (Set.range s ∪ ({z} ∪ (Set.range Q ∪ Set.range b))) : Set T) := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
        simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range] at hy
        rcases hy with hs | hzqb
        · rcases hs with ⟨f, hf⟩
          subst y
          exact (h₁derivative (s f) (fun k => hbulkDerivative k f)).trans
            (h₂derivative (s f) (fun k => hbulkDerivative k f)).symm
        · rcases hzqb with hz | hqb
          · subst y
            exact h₁z.trans h₂z.symm
          · rcases hqb with hq | hb
            · rcases hq with ⟨curve, hcurve⟩
              subst y
              exact (h₁Q curve).trans (h₂Q curve).symm
            · rcases hb with ⟨bulkIndex, hbulk⟩
              subst y
              exact (h₁b bulkIndex).trans (h₂b bulkIndex).symm
    | algebraMap r => simp
    | add x y _ _ hx hy =>
        calc
          σ₁ (x + y) = σ₁ x + σ₁ y := map_add σ₁ x y
          _ = σ₂ x + σ₂ y := by rw [hx, hy]
          _ = σ₂ (x + y) := (map_add σ₂ x y).symm
    | mul x y _ _ hx hy =>
        calc
          σ₁ (x * y) = σ₁ x * σ₁ y := map_mul σ₁ x y
          _ = σ₂ x * σ₂ y := by rw [hx, hy]
          _ = σ₂ (x * y) := (map_mul σ₂ x y).symm
  have hfun := Continuous.ext_on hdense h₁continuous h₂continuous hEq
  apply AlgHom.ext
  intro x
  exact congrFun hfun x

end HodgeAtoms
