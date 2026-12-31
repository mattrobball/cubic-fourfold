module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
import TauCeti.Algebra.Homology.DerivedCategory.Coproduct
import TauCeti.Algebra.Homology.ModelCategory.KInjective.Resolution

@[expose] public section

open CategoryTheory Limits Pretriangulated

namespace HodgeAtoms

universe w

/-- A pretriangulated category with countable coproducts of copies of each object is idempotent
complete (Neeman, *Triangulated categories*, Proposition 1.6.8): an idempotent `p` on `X` is split
by the cone of `1 - σ` on `∐ X`, where `σ` sends slot `n` to slot `n + 1` through `p`. -/
private theorem isIdempotentComplete_of_countableCoproducts {D : Type*} [Category D]
    [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated D] [∀ X : D, HasCoproduct fun _ : ℕ => X] : IsIdempotentComplete D := by
  refine ⟨fun X p hp => ?_⟩
  let ι : ℕ → (X ⟶ ∐ fun _ : ℕ => X) := Sigma.ι (fun _ : ℕ => X)
  let σ : (∐ fun _ : ℕ => X) ⟶ ∐ fun _ : ℕ => X := Sigma.desc fun n => p ≫ ι (n + 1)
  let φ : (∐ fun _ : ℕ => X) ⟶ ∐ fun _ : ℕ => X := 𝟙 _ - σ
  have hιφ : ∀ n, ι n ≫ φ = ι n - p ≫ ι (n + 1) := fun n => by
    simp [φ, σ, ι, Preadditive.comp_sub]
  obtain ⟨Y, π, δ, hT⟩ := distinguished_cocone_triangle φ
  -- a left inverse of φ, built from finite sums
  let ρ : (∐ fun _ : ℕ => X) ⟶ ∐ fun _ : ℕ => X :=
    Sigma.desc fun n => (𝟙 X - p) ≫ ι n - p ≫ ∑ k ∈ Finset.range n, ι k
  have hιρ : ∀ n, ι n ≫ ρ = (𝟙 X - p) ≫ ι n - p ≫ ∑ k ∈ Finset.range n, ι k := fun n => by
    simp [ρ, ι]
  have hρ : φ ≫ ρ = 𝟙 _ := by
    refine Sigma.hom_ext _ _ fun n => ?_
    change ι n ≫ φ ≫ ρ = ι n ≫ 𝟙 _
    rw [← Category.assoc, hιφ, Preadditive.sub_comp, Category.assoc, hιρ, hιρ,
      Finset.sum_range_succ]
    simp only [Preadditive.comp_sub, Preadditive.comp_add, Preadditive.sub_comp,
      ← Category.assoc, hp, Category.id_comp, Category.comp_id, sub_self]
    abel
  have hδ : δ = 0 := by
    have h0 : δ ≫ (shiftFunctor D (1 : ℤ)).map φ = 0 := comp_distTriang_mor_zero₃₁ _ hT
    calc δ = δ ≫ (shiftFunctor D (1 : ℤ)).map (φ ≫ ρ) := by rw [hρ, CategoryTheory.Functor.map_id, Category.comp_id]
      _ = 0 := by rw [CategoryTheory.Functor.map_comp, ← Category.assoc, h0, zero_comp]
  have hπ : Epi π := Triangle.epi₂ _ hT hδ
  let ψ : (∐ fun _ : ℕ => X) ⟶ X := Sigma.desc fun _ => p
  have hφψ : φ ≫ ψ = 0 := by
    refine Sigma.hom_ext _ _ fun n => ?_
    change ι n ≫ φ ≫ ψ = ι n ≫ 0
    rw [← Category.assoc, hιφ]
    simp [ψ, ι, hp]
  obtain ⟨b, hb⟩ := Triangle.yoneda_exact₂ _ hT ψ hφψ
  replace hb : ψ = π ≫ b := hb
  let a : X ⟶ Y := ι 0 ≫ π
  have hφπ : φ ≫ π = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have hc : ∀ n, ι n ≫ π = p ≫ ι (n + 1) ≫ π := fun n => by
    have := congrArg (fun f => ι n ≫ f) hφπ
    simp only [← Category.assoc, hιφ, Preadditive.sub_comp, comp_zero] at this
    rw [← Category.assoc]; exact sub_eq_zero.1 this
  have hpc : ∀ n, p ≫ ι n ≫ π = ι n ≫ π := fun n => by
    rw [hc n, ← Category.assoc, hp]
  have hc0 : ∀ n, ι n ≫ π = ι 0 ≫ π := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [← ih, hc n, hpc]
  refine ⟨Y, b, a, ?_, ?_⟩
  · rw [← cancel_epi π, ← Category.assoc, ← hb, Category.comp_id]
    refine Sigma.hom_ext _ _ fun n => ?_
    change ι n ≫ ψ ≫ a = ι n ≫ π
    rw [← Category.assoc]
    simp only [ψ, ι, Sigma.ι_comp_desc]
    change p ≫ ι 0 ≫ π = ι n ≫ π
    rw [hpc, hc0 n]
  · change (ι 0 ≫ π) ≫ b = p
    rw [Category.assoc, ← hb]
    simp [ψ, ι]


/-- For Mathlib's abelian structure, sheaves of modules on a small site form a Grothendieck
abelian category. -/
private lemma exists_isGrothendieckAbelian {C : Type w} [SmallCategory.{w} C]
    {J : GrothendieckTopology C} (R : Sheaf J RingCat.{w}) :
    ∃ _ : Abelian (SheafOfModules.{w} R), IsGrothendieckAbelian.{w} (SheafOfModules.{w} R) :=
  ⟨inferInstance, inferInstance⟩

/-- For any small site `(C, J)` and sheaf of rings `R`, the derived category of
sheaves of `R`-modules has all small coproducts and is idempotent complete. -/
@[blueprint "derived_sheaf_modules_coproducts_idempotent_complete"]
theorem derivedSheafModules_hasCoproducts_and_isIdempotentComplete
    {C : Type w} [SmallCategory.{w} C] {J : GrothendieckTopology C}
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J RingCat.{w})
    [Abelian (SheafOfModules.{w} R)]
    [HasDerivedCategory.{w} (SheafOfModules.{w} R)] :
    HasCoproducts.{w} (DerivedCategory.{w} (SheafOfModules.{w} R)) ∧
      IsIdempotentComplete (DerivedCategory.{w} (SheafOfModules.{w} R)) := by
  have hG : IsGrothendieckAbelian.{w} (SheafOfModules.{w} R) := by
    have h := (exists_isGrothendieckAbelian R).choose_spec
    exact
      { locallySmall := h.locallySmall
        hasFilteredColimitsOfSize := h.hasFilteredColimitsOfSize
        ab5OfSize := h.ab5OfSize
        hasSeparator := h.hasSeparator }
  have hC : HasCoproducts.{w} (DerivedCategory.{w} (SheafOfModules.{w} R)) :=
    ⟨fun J => inferInstance⟩
  refine ⟨hC, ?_⟩
  exact isIdempotentComplete_of_countableCoproducts


end HodgeAtoms
