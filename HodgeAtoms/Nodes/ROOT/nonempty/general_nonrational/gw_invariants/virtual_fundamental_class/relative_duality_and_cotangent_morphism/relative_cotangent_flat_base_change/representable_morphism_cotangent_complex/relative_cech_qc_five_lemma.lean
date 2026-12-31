module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
import Mathlib.Tactic.IntervalCases

public section

namespace HodgeAtoms.Stack

open CategoryTheory Pretriangulated Limits
open CategoryTheory.Pretriangulated

universe w v

/-- Five-lemma step for homology of two triangles: if the connecting-homo δ maps
on both triangles vanish and the first, second and fourth homology maps are
isomorphisms, so is the middle homology map. -/
@[blueprint "relative_cech_qc_five_lemma"]
theorem relativeCechQcFiveLemma
    {C : Type v} [Category.{w} C] [Abelian C] [HasDerivedCategory.{w} C]
    (T T' : Triangle (DerivedCategory C))
    (hT : T ∈ CategoryTheory.Pretriangulated.distinguishedTriangles)
    (hT' : T' ∈ CategoryTheory.Pretriangulated.distinguishedTriangles)
    (j : ℤ)
    (f₀ : (DerivedCategory.homologyFunctor C (j - 1)).obj T.obj₃ ⟶
      (DerivedCategory.homologyFunctor C (j - 1)).obj T'.obj₃)
    (f₁ : (DerivedCategory.homologyFunctor C j).obj T.obj₁ ⟶
      (DerivedCategory.homologyFunctor C j).obj T'.obj₁)
    (f₂ : (DerivedCategory.homologyFunctor C j).obj T.obj₂ ⟶
      (DerivedCategory.homologyFunctor C j).obj T'.obj₂)
    (f₃ : (DerivedCategory.homologyFunctor C j).obj T.obj₃ ⟶
      (DerivedCategory.homologyFunctor C j).obj T'.obj₃)
    (f₄ : (DerivedCategory.homologyFunctor C (j + 1)).obj T.obj₁ ⟶
      (DerivedCategory.homologyFunctor C (j + 1)).obj T'.obj₁)
    (hsq₁ : (DerivedCategory.homologyFunctor C j).map T.mor₁ ≫ f₂ =
      f₁ ≫ (DerivedCategory.homologyFunctor C j).map T'.mor₁)
    (hsq₂ : (DerivedCategory.homologyFunctor C j).map T.mor₂ ≫ f₃ =
      f₂ ≫ (DerivedCategory.homologyFunctor C j).map T'.mor₂)
    (hz0 : ∀ (h' : (j - 1) + 1 = j), DerivedCategory.HomologySequence.δ T (j - 1) j h' = 0)
    (hz0' : ∀ (h' : (j - 1) + 1 = j), DerivedCategory.HomologySequence.δ T' (j - 1) j h' = 0)
    (hz3 : ∀ (h' : j + 1 = j + 1), DerivedCategory.HomologySequence.δ T j (j + 1) h' = 0)
    (hz3' : ∀ (h' : j + 1 = j + 1), DerivedCategory.HomologySequence.δ T' j (j + 1) h' = 0)
    [IsIso f₀] [IsIso f₁] [IsIso f₃] :
    IsIso f₂ := by
  let R₁ := ComposableArrows.mk₄
    (DerivedCategory.HomologySequence.δ T (j - 1) j (by omega))
    ((DerivedCategory.homologyFunctor C j).map T.mor₁)
    ((DerivedCategory.homologyFunctor C j).map T.mor₂)
    (DerivedCategory.HomologySequence.δ T j (j + 1) (by omega))
  let R₂ := ComposableArrows.mk₄
    (DerivedCategory.HomologySequence.δ T' (j - 1) j (by omega))
    ((DerivedCategory.homologyFunctor C j).map T'.mor₁)
    ((DerivedCategory.homologyFunctor C j).map T'.mor₂)
    (DerivedCategory.HomologySequence.δ T' j (j + 1) (by omega))
  have e₀ : R₁.map' 0 1 = DerivedCategory.HomologySequence.δ T (j - 1) j (by omega) := by dsimp [R₁]
  have e₁ : R₁.map' 1 2 = (DerivedCategory.homologyFunctor C j).map T.mor₁ := by dsimp [R₁]
  have e₂ : R₁.map' 2 3 = (DerivedCategory.homologyFunctor C j).map T.mor₂ := by dsimp [R₁]
  have e₃ : R₁.map' 3 4 = DerivedCategory.HomologySequence.δ T j (j + 1) (by omega) := by dsimp [R₁]
  have e₀' : R₂.map' 0 1 = DerivedCategory.HomologySequence.δ T' (j - 1) j (by omega) := by dsimp [R₂]
  have e₁' : R₂.map' 1 2 = (DerivedCategory.homologyFunctor C j).map T'.mor₁ := by dsimp [R₂]
  have e₂' : R₂.map' 2 3 = (DerivedCategory.homologyFunctor C j).map T'.mor₂ := by dsimp [R₂]
  have e₃' : R₂.map' 3 4 = DerivedCategory.HomologySequence.δ T' j (j + 1) (by omega) := by dsimp [R₂]
  have hR₁ : R₁.Exact := {
    zero := by
      intro i hi
      have hi2 : i ≤ 2 := by omega
      interval_cases i
      · rw [e₀, e₁]
        exact DerivedCategory.HomologySequence.δ_comp T hT (j - 1) j
      · rw [e₁, e₂, ← Functor.map_comp, Pretriangulated.comp_distTriang_mor_zero₁₂ _ hT,
          Functor.map_zero]
      · rw [e₂, e₃]
        exact DerivedCategory.HomologySequence.comp_δ T hT j (j + 1)
    exact := by
      intro i hi
      have hi2 : i ≤ 2 := by omega
      interval_cases i <;>
        first
        | exact DerivedCategory.HomologySequence.exact₁ T hT (j - 1) j
        | exact DerivedCategory.HomologySequence.exact₂ T hT j
        | exact DerivedCategory.HomologySequence.exact₃ T hT j (j + 1) }
  have hR₂ : R₂.Exact := {
    zero := by
      intro i hi
      have hi2 : i ≤ 2 := by omega
      interval_cases i
      · rw [e₀', e₁']
        exact DerivedCategory.HomologySequence.δ_comp T' hT' (j - 1) j
      · rw [e₁', e₂', ← Functor.map_comp, Pretriangulated.comp_distTriang_mor_zero₁₂ _ hT',
          Functor.map_zero]
      · rw [e₂', e₃']
        exact DerivedCategory.HomologySequence.comp_δ T' hT' j (j + 1)
    exact := by
      intro i hi
      have hi2 : i ≤ 2 := by omega
      interval_cases i <;>
        first
        | exact DerivedCategory.HomologySequence.exact₁ T' hT' (j - 1) j
        | exact DerivedCategory.HomologySequence.exact₂ T' hT' j
        | exact DerivedCategory.HomologySequence.exact₃ T' hT' j (j + 1) }
  let φ := ComposableArrows.homMk₄ (f := R₁) (g := R₂) f₀ f₁ f₂ f₃ f₄
    (by simp only [e₀, e₀', hz0, hz0', CategoryTheory.Limits.zero_comp,
      CategoryTheory.Limits.comp_zero])
    (by rw [e₁, e₁']; exact hsq₁)
    (by rw [e₂, e₂']; exact hsq₂)
    (by simp only [e₃, e₃', hz3, hz3', CategoryTheory.Limits.zero_comp,
      CategoryTheory.Limits.comp_zero])
  have ea0 : ComposableArrows.app' φ 0 = f₀ := rfl
  have ea1 : ComposableArrows.app' φ 1 = f₁ := rfl
  have ea2 : ComposableArrows.app' φ 2 = f₂ := rfl
  have ea3 : ComposableArrows.app' φ 3 = f₃ := rfl
  have ea4 : ComposableArrows.app' φ 4 = f₄ := rfl
  have hmono : Mono (ComposableArrows.app' φ 2) := by
    apply CategoryTheory.Abelian.mono_of_epi_of_mono_of_mono
      (ComposableArrows.δlastFunctor.map φ)
      (R₁.exact_iff_δlast.1 hR₁).1
      (R₂.exact_iff_δlast.1 hR₂).1
    · dsimp [φ]
      infer_instance
    · dsimp [φ]
      infer_instance
    · change Mono f₃
      infer_instance
  rw [ea2] at hmono

  let Z := (CategoryTheory.Limits.HasZeroObject.zero' (C := C)).zero
  let R₁e := ComposableArrows.mk₃
    ((DerivedCategory.homologyFunctor C j).map T.mor₁)
    ((DerivedCategory.homologyFunctor C j).map T.mor₂)
    (0 : (DerivedCategory.homologyFunctor C j).obj T.obj₃ ⟶ Z)
  let R₂e := ComposableArrows.mk₃
    ((DerivedCategory.homologyFunctor C j).map T'.mor₁)
    ((DerivedCategory.homologyFunctor C j).map T'.mor₂)
    (0 : (DerivedCategory.homologyFunctor C j).obj T'.obj₃ ⟶ Z)
  have hR₁e : R₁e.Exact := {
    zero := by
      intro i hi
      have hi2 : i ≤ 1 := by omega
      interval_cases i
      · dsimp [R₁e]
        rw [← Functor.map_comp, Pretriangulated.comp_distTriang_mor_zero₁₂ _ hT,
          Functor.map_zero]
      · simp [R₁e]
    exact := by
      intro i hi
      have hi2 : i ≤ 1 := by omega
      interval_cases i
      · exact DerivedCategory.HomologySequence.exact₂ T hT j
      · have hS := DerivedCategory.HomologySequence.exact₃ T hT j (j + 1)
        have hd₂ : Epi ((DerivedCategory.homologyFunctor C j).map T.mor₂) :=
          hS.epi_f (hz3 (by omega))
        apply (CategoryTheory.ShortComplex.exact_iff_epi (S := _) (by simp [R₁e])).2
        simpa [R₁e] using hd₂ }
  have hR₂e : R₂e.Exact := {
    zero := by
      intro i hi
      have hi2 : i ≤ 1 := by omega
      interval_cases i
      · dsimp [R₂e]
        rw [← Functor.map_comp, Pretriangulated.comp_distTriang_mor_zero₁₂ _ hT',
          Functor.map_zero]
      · simp [R₂e]
    exact := by
      intro i hi
      have hi2 : i ≤ 1 := by omega
      interval_cases i
      · exact DerivedCategory.HomologySequence.exact₂ T' hT' j
      · have hS := DerivedCategory.HomologySequence.exact₃ T' hT' j (j + 1)
        have hd₂ : Epi ((DerivedCategory.homologyFunctor C j).map T'.mor₂) :=
          hS.epi_f (hz3' (by omega))
        apply (CategoryTheory.ShortComplex.exact_iff_epi (S := _) (by simp [R₂e])).2
        simpa [R₂e] using hd₂ }
  have e₁e : R₁e.map' 0 1 = (DerivedCategory.homologyFunctor C j).map T.mor₁ := by
    rfl
  have e₂e : R₁e.map' 1 2 = (DerivedCategory.homologyFunctor C j).map T.mor₂ := by
    rfl
  have e₁e' : R₂e.map' 0 1 = (DerivedCategory.homologyFunctor C j).map T'.mor₁ := by
    rfl
  have e₂e' : R₂e.map' 1 2 = (DerivedCategory.homologyFunctor C j).map T'.mor₂ := by
    rfl
  let ψ : R₁e ⟶ R₂e := ComposableArrows.homMk₃ f₁ f₂ f₃ (0 : Z ⟶ Z)
    (by rw [e₁e, e₁e']; exact hsq₁)
    (by rw [e₂e, e₂e']; exact hsq₂)
    (by simp [R₁e, R₂e])
  have eb0 : ComposableArrows.app' ψ 0 = f₁ := rfl
  have eb1 : ComposableArrows.app' ψ 1 = f₂ := rfl
  have eb2 : ComposableArrows.app' ψ 2 = f₃ := rfl
  have eb3 : ComposableArrows.app' ψ 3 = (0 : Z ⟶ Z) := rfl
  have hepi : Epi (ComposableArrows.app' ψ 1) :=
    CategoryTheory.Abelian.epi_of_epi_of_epi_of_mono ψ hR₁e hR₂e
      (by rw [eb0]; infer_instance)
      (by rw [eb2]; infer_instance)
      (by rw [eb3]; infer_instance)
  rw [eb1] at hepi
  have hmono' : Mono f₂ := hmono
  have hepi' : Epi f₂ := hepi
  exact CategoryTheory.isIso_of_mono_of_epi f₂

end HodgeAtoms.Stack
