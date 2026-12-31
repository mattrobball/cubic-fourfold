module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
public import Mathlib.CategoryTheory.Triangulated.Rotate
import Mathlib.Tactic.IntervalCases

@[expose] public noncomputable section

open CategoryTheory Pretriangulated
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

-- The homology claims of the absolute obstruction theory, proved from the homotopy-fiber
-- data and the abelian four-lemma variants applied to the five-term rows of the long exact
-- sequences. The data is the same that `stableMapAbsoluteObstructionTheory_fiberData`
-- produces; here we prove the two homology claims for the `morphism` returned there.
--
-- The argument uses the map of long exact sequences between the rotation of the
-- homotopy-fiber triangle and the cotangent-transitivity triangle, with components
-- `rel.morphism` on the first term, the identity on the second, and `morphism⟦1⟧'` on the
-- third, and no amplitude hypothesis on the transitivity object.

/-- `H⁰` of the morphism of the absolute obstruction theory is an isomorphism. -/
theorem stableMapAbsoluteObstructionTheory_isoH0
    {X B S : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X B) (h : StackInGroupoids.Hom B S)
    (f : StackInGroupoids.Hom X S) (hf : f = g.vcomp h)
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
    (rel : RelativePerfectObstructionTheory g hX hB)
    (pF : RelativeDmCotangentPresentation f)
    (trans : StackCotangentTransitivityForComposite g h hX hB hS
      rel.presentation (hf ▸ pF))
    (hfbr : HomotopyFiberOfMorphism (rel.morphism ≫ trans.transitivity))
    (morphism : hfbr.fiber ⟶
      (hf ▸ pF : RelativeDmCotangentPresentation (g.vcomp h)).cotangentObject hX hS)
    (comm_changeBase : morphism ≫
        relativeDmCotangentChangeBaseMap h _ trans.chartComparison hX hB hS =
      hfbr.inclusion ≫ rel.morphism)
    (comm_out : hfbr.out ≫ (shiftFunctor _ (1 : ℤ)).map morphism = trans.middle) :
    IsIso ((DerivedCategory.homologyFunctor _ 0).map morphism) := by
  -- name the coefficient category once
  let C := SheafOfModules.{u + 1}
    (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
  -- the two triangles, and the rotation of the homotopy-fiber triangle
  let T₁ := Triangle.mk hfbr.inclusion (rel.morphism ≫ trans.transitivity) hfbr.out
  let T₁r := T₁.rotate
  let T₂ := Triangle.mk trans.transitivity trans.middle trans.boundary
  have hT₁ : T₁ ∈ distTriang _ := hfbr.distinguished
  have hT₁r : T₁r ∈ distTriang _ := Pretriangulated.rot_of_distTriang T₁ hT₁
  have hT₂ : T₂ ∈ distTriang _ := trans.distinguished
  have hT₁r₁ : T₁r.mor₁ = rel.morphism ≫ trans.transitivity := rfl
  have hT₁r₂ : T₁r.mor₂ = hfbr.out := rfl
  have hT₁r₃ : T₁r.mor₃ = -(hfbr.inclusion⟦(1 : ℤ)⟧') := rfl
  have hT₂₁ : T₂.mor₁ = trans.transitivity := rfl
  have hT₂₂ : T₂.mor₂ = trans.middle := rfl
  have hT₂₃ : T₂.mor₃ = trans.boundary := rfl
  -- the third square of the rotated triangle morphism; from `comm_changeBase`
  -- and `trans.boundary_eq`
  have hcomm₃ : T₁r.mor₃ ≫ (shiftFunctor _ (1 : ℤ)).map rel.morphism =
      (shiftFunctor _ (1 : ℤ)).map morphism ≫ trans.boundary := by
    rw [hT₁r₃, trans.boundary_eq, Preadditive.neg_comp, Preadditive.comp_neg,
      ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, comm_changeBase]
  -- naturality with respect to the connecting homomorphism
  have hwnat : ∀ k : ℤ, ((DerivedCategory.homologyFunctor _ 0).shift k).map
        ((shiftFunctor _ (1 : ℤ)).map morphism) ≫
          DerivedCategory.HomologySequence.δ T₂ k (k + 1) =
        DerivedCategory.HomologySequence.δ T₁r k (k + 1) ≫
          ((DerivedCategory.homologyFunctor _ 0).shift (k + 1)).map rel.morphism := by
    intro k
    dsimp [DerivedCategory.HomologySequence.δ]
    rw [← Functor.shiftMap_comp' (DerivedCategory.homologyFunctor _ 0)
        ((shiftFunctor _ (1 : ℤ)).map morphism) T₂.mor₃ k (k + 1) _,
      ← Functor.shiftMap_comp (DerivedCategory.homologyFunctor _ 0)
        T₁r.mor₃ rel.morphism k (k + 1) _, hT₂₃, hcomm₃]
  -- five-term rows covering degrees `-1` and `0`
  let R₁ := ComposableArrows.mk₅
    (DerivedCategory.HomologySequence.δ T₁r (-2) (-1))
    ((DerivedCategory.homologyFunctor _ (-1)).map T₁r.mor₁)
    ((DerivedCategory.homologyFunctor _ (-1)).map T₁r.mor₂)
    (DerivedCategory.HomologySequence.δ T₁r (-1) 0)
    ((DerivedCategory.homologyFunctor _ 0).map T₁r.mor₁)
  let R₂ := ComposableArrows.mk₅
    (DerivedCategory.HomologySequence.δ T₂ (-2) (-1))
    ((DerivedCategory.homologyFunctor _ (-1)).map T₂.mor₁)
    ((DerivedCategory.homologyFunctor _ (-1)).map T₂.mor₂)
    (DerivedCategory.HomologySequence.δ T₂ (-1) 0)
    ((DerivedCategory.homologyFunctor _ 0).map T₂.mor₁)
  have e₀ : R₁.map' 0 1 = DerivedCategory.HomologySequence.δ T₁r (-2) (-1) := by
    dsimp [R₁]
  have e₁ : R₁.map' 1 2 =
      (DerivedCategory.homologyFunctor _ (-1)).map T₁r.mor₁ := by
    dsimp [R₁]
  have e₂ : R₁.map' 2 3 =
      (DerivedCategory.homologyFunctor _ (-1)).map T₁r.mor₂ := by
    dsimp [R₁]
  have e₃ : R₁.map' 3 4 = DerivedCategory.HomologySequence.δ T₁r (-1) 0 := by
    dsimp [R₁]
  have e₄ : R₁.map' 4 5 =
      (DerivedCategory.homologyFunctor _ 0).map T₁r.mor₁ := by
    dsimp [R₁]
  have e₀' : R₂.map' 0 1 = DerivedCategory.HomologySequence.δ T₂ (-2) (-1) := by
    dsimp [R₂]
  have e₁' : R₂.map' 1 2 =
      (DerivedCategory.homologyFunctor _ (-1)).map T₂.mor₁ := by
    dsimp [R₂]
  have e₂' : R₂.map' 2 3 =
      (DerivedCategory.homologyFunctor _ (-1)).map T₂.mor₂ := by
    dsimp [R₂]
  have e₃' : R₂.map' 3 4 = DerivedCategory.HomologySequence.δ T₂ (-1) 0 := by
    dsimp [R₂]
  have e₄' : R₂.map' 4 5 =
      (DerivedCategory.homologyFunctor _ 0).map T₂.mor₁ := by
    dsimp [R₂]
  have hR₁ : R₁.Exact := {
    zero := by
      intro i hi
      have hi4 : i ≤ 3 := by omega
      interval_cases i
      · rw [e₀, e₁]
        exact DerivedCategory.HomologySequence.δ_comp T₁r hT₁r (-2) (-1) (by omega)
      · rw [e₁, e₂, ← CategoryTheory.Functor.map_comp,
          Pretriangulated.comp_distTriang_mor_zero₁₂ _ hT₁r, Functor.map_zero]
      · rw [e₂, e₃]
        exact DerivedCategory.HomologySequence.comp_δ T₁r hT₁r (-1) 0 (by omega)
      · rw [e₃, e₄]
        exact DerivedCategory.HomologySequence.δ_comp T₁r hT₁r (-1) 0 (by omega)
    exact := by
      intro i hi
      have hi4 : i ≤ 3 := by omega
      interval_cases i <;>
        first
        | exact DerivedCategory.HomologySequence.exact₁ T₁r hT₁r (-2) (-1) (by omega)
        | exact DerivedCategory.HomologySequence.exact₂ T₁r hT₁r (-1)
        | exact DerivedCategory.HomologySequence.exact₃ T₁r hT₁r (-1) 0 (by omega)
        | exact DerivedCategory.HomologySequence.exact₁ T₁r hT₁r (-1) 0 (by omega) }
  have hR₂ : R₂.Exact := {
    zero := by
      intro i hi
      have hi4 : i ≤ 3 := by omega
      interval_cases i
      · rw [e₀', e₁']
        exact DerivedCategory.HomologySequence.δ_comp T₂ hT₂ (-2) (-1) (by omega)
      · rw [e₁', e₂', ← CategoryTheory.Functor.map_comp,
          Pretriangulated.comp_distTriang_mor_zero₁₂ _ hT₂, Functor.map_zero]
      · rw [e₂', e₃']
        exact DerivedCategory.HomologySequence.comp_δ T₂ hT₂ (-1) 0 (by omega)
      · rw [e₃', e₄']
        exact DerivedCategory.HomologySequence.δ_comp T₂ hT₂ (-1) 0 (by omega)
    exact := by
      intro i hi
      have hi4 : i ≤ 3 := by omega
      interval_cases i <;>
        first
        | exact DerivedCategory.HomologySequence.exact₁ T₂ hT₂ (-2) (-1) (by omega)
        | exact DerivedCategory.HomologySequence.exact₂ T₂ hT₂ (-1)
        | exact DerivedCategory.HomologySequence.exact₃ T₂ hT₂ (-1) 0 (by omega)
        | exact DerivedCategory.HomologySequence.exact₁ T₂ hT₂ (-1) 0 (by omega) }
  let φ : R₁ ⟶ R₂ := ComposableArrows.homMk₅ (f := R₁) (g := R₂)
    ((DerivedCategory.homologyFunctor _ (-2)).map (morphism⟦1⟧'))
    ((DerivedCategory.homologyFunctor _ (-1)).map rel.morphism)
    ((DerivedCategory.homologyFunctor _ (-1)).map (𝟙 _))
    ((DerivedCategory.homologyFunctor _ (-1)).map (morphism⟦1⟧'))
    ((DerivedCategory.homologyFunctor _ 0).map rel.morphism)
    ((DerivedCategory.homologyFunctor _ 0).map (𝟙 _))
    (by rw [e₀, e₀']; exact (hwnat (-2)).symm)
    (by rw [e₁, e₁', hT₁r₁, hT₂₁, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id];
        exact CategoryTheory.Category.comp_id _)
    (by rw [e₂, e₂', hT₁r₂, hT₂₂]; simp only [CategoryTheory.Functor.map_id,
        ← CategoryTheory.Functor.map_comp, comm_out];
        exact (CategoryTheory.Category.id_comp _).symm)
    (by rw [e₃, e₃']; exact (hwnat (-1)).symm)
    (by rw [e₄, e₄', hT₁r₁, hT₂₁, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id];
        exact CategoryTheory.Category.comp_id _)
  have ea1 : ComposableArrows.app' φ 1 =
      (DerivedCategory.homologyFunctor _ (-1)).map rel.morphism := rfl
  have ea2 : ComposableArrows.app' φ 2 =
      (DerivedCategory.homologyFunctor _ (-1)).map (𝟙 _) := rfl
  have ea3 : ComposableArrows.app' φ 3 =
      (DerivedCategory.homologyFunctor _ (-1)).map (morphism⟦1⟧') := rfl
  have ea4 : ComposableArrows.app' φ 4 =
      (DerivedCategory.homologyFunctor _ 0).map rel.morphism := rfl
  have ea5 : ComposableArrows.app' φ 5 =
      (DerivedCategory.homologyFunctor _ 0).map (𝟙 _) := rfl
  -- `Mono (H⁰ morphism)` from the mono four-lemma at positions `1,2,3,4`
  have hmono13 : Mono (ComposableArrows.app' φ 3) := by
    apply CategoryTheory.Abelian.mono_of_epi_of_mono_of_mono''
      (show (1 : ℕ) + 3 ≤ 5 by omega) hR₁ hR₂ φ 1 2 3 4 rfl rfl rfl rfl
    · rw [ea1]; exact rel.epiHMinus1
    · rw [ea2, CategoryTheory.Functor.map_id]; infer_instance
    · rw [ea4]; haveI := rel.isoH0; infer_instance
  -- `Epi (H⁰ morphism)` from the epi four-lemma at positions `2,3,4,5`
  have hepi13 : Epi (ComposableArrows.app' φ 3) := by
    apply CategoryTheory.Abelian.epi_of_epi_of_epi_of_mono''
      (show (2 : ℕ) + 3 ≤ 5 by omega) hR₁ hR₂ φ 2 3 4 5 rfl rfl rfl rfl
    · rw [ea2, CategoryTheory.Functor.map_id]; infer_instance
    · rw [ea4]; haveI := rel.isoH0; infer_instance
    · rw [ea5, CategoryTheory.Functor.map_id]; infer_instance
  -- transfer from `H⁻¹ (morphism⟦1⟧')` to `H⁰ (morphism)` via `shiftIso`
  have h001 : (1 : ℤ) + (-1) = 0 := by omega
  let F₀ := DerivedCategory.homologyFunctor C 0
  have hnat := Functor.shiftIso_hom_naturality F₀ 1 (-1) 0 h001 morphism
  have hnat' : (DerivedCategory.homologyFunctor _ (-1)).map
        ((shiftFunctor _ (1 : ℤ)).map morphism) ≫
          (F₀.shiftIso 1 (-1) 0 h001).hom.app _ =
        (F₀.shiftIso 1 (-1) 0 h001).hom.app _ ≫
          (DerivedCategory.homologyFunctor _ 0).map morphism :=
    hnat
  rw [ea3] at hmono13 hepi13
  have hmono : Mono ((DerivedCategory.homologyFunctor _ 0).map morphism) := by
    have h1 : Mono ((DerivedCategory.homologyFunctor _ (-1)).map
        ((shiftFunctor _ (1 : ℤ)).map morphism) ≫
          (F₀.shiftIso 1 (-1) 0 h001).hom.app _) :=
      inferInstance
    rw [hnat'] at h1
    exact (mono_comp_iff_of_isIso _ _).mp h1
  have hepi : Epi ((DerivedCategory.homologyFunctor _ 0).map morphism) := by
    have h1 : Epi ((DerivedCategory.homologyFunctor _ (-1)).map
        ((shiftFunctor _ (1 : ℤ)).map morphism) ≫
          (F₀.shiftIso 1 (-1) 0 h001).hom.app _) :=
      (epi_comp_iff_of_epi _ _).mpr inferInstance
    rw [hnat'] at h1
    exact (epi_comp_iff_of_epi _ _).mp h1
  letI := hmono
  letI := hepi
  exact CategoryTheory.isIso_of_mono_of_epi _

/-- `H⁻¹` of the morphism of the absolute obstruction theory is an epimorphism. -/
theorem stableMapAbsoluteObstructionTheory_epiHMinus1
    {X B S : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X B) (h : StackInGroupoids.Hom B S)
    (f : StackInGroupoids.Hom X S) (hf : f = g.vcomp h)
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
    (rel : RelativePerfectObstructionTheory g hX hB)
    (pF : RelativeDmCotangentPresentation f)
    (trans : StackCotangentTransitivityForComposite g h hX hB hS
      rel.presentation (hf ▸ pF))
    (hfbr : HomotopyFiberOfMorphism (rel.morphism ≫ trans.transitivity))
    (morphism : hfbr.fiber ⟶
      (hf ▸ pF : RelativeDmCotangentPresentation (g.vcomp h)).cotangentObject hX hS)
    (comm_changeBase : morphism ≫
        relativeDmCotangentChangeBaseMap h _ trans.chartComparison hX hB hS =
      hfbr.inclusion ≫ rel.morphism)
    (comm_out : hfbr.out ≫ (shiftFunctor _ (1 : ℤ)).map morphism = trans.middle) :
    Epi ((DerivedCategory.homologyFunctor _ (-1)).map morphism) := by
  -- name the coefficient category once
  let C := SheafOfModules.{u + 1}
    (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
  -- the two triangles, and the rotation of the homotopy-fiber triangle
  let T₁ := Triangle.mk hfbr.inclusion (rel.morphism ≫ trans.transitivity) hfbr.out
  let T₁r := T₁.rotate
  let T₂ := Triangle.mk trans.transitivity trans.middle trans.boundary
  have hT₁ : T₁ ∈ distTriang _ := hfbr.distinguished
  have hT₁r : T₁r ∈ distTriang _ := Pretriangulated.rot_of_distTriang T₁ hT₁
  have hT₂ : T₂ ∈ distTriang _ := trans.distinguished
  have hT₁r₁ : T₁r.mor₁ = rel.morphism ≫ trans.transitivity := rfl
  have hT₁r₂ : T₁r.mor₂ = hfbr.out := rfl
  have hT₁r₃ : T₁r.mor₃ = -(hfbr.inclusion⟦(1 : ℤ)⟧') := rfl
  have hT₂₁ : T₂.mor₁ = trans.transitivity := rfl
  have hT₂₂ : T₂.mor₂ = trans.middle := rfl
  have hT₂₃ : T₂.mor₃ = trans.boundary := rfl
  -- the third square of the rotated triangle morphism; from `comm_changeBase`
  -- and `trans.boundary_eq`
  have hcomm₃ : T₁r.mor₃ ≫ (shiftFunctor _ (1 : ℤ)).map rel.morphism =
      (shiftFunctor _ (1 : ℤ)).map morphism ≫ trans.boundary := by
    rw [hT₁r₃, trans.boundary_eq, Preadditive.neg_comp, Preadditive.comp_neg,
      ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, comm_changeBase]
  -- naturality with respect to the connecting homomorphism
  have hwnat : ∀ k : ℤ, ((DerivedCategory.homologyFunctor _ 0).shift k).map
        ((shiftFunctor _ (1 : ℤ)).map morphism) ≫
          DerivedCategory.HomologySequence.δ T₂ k (k + 1) =
        DerivedCategory.HomologySequence.δ T₁r k (k + 1) ≫
          ((DerivedCategory.homologyFunctor _ 0).shift (k + 1)).map rel.morphism := by
    intro k
    dsimp [DerivedCategory.HomologySequence.δ]
    rw [← Functor.shiftMap_comp' (DerivedCategory.homologyFunctor _ 0)
        ((shiftFunctor _ (1 : ℤ)).map morphism) T₂.mor₃ k (k + 1) _,
      ← Functor.shiftMap_comp (DerivedCategory.homologyFunctor _ 0)
        T₁r.mor₃ rel.morphism k (k + 1) _, hT₂₃, hcomm₃]
  -- five-term rows covering degrees `-2` and `-1`
  let R₁ := ComposableArrows.mk₅
    (DerivedCategory.HomologySequence.δ T₁r (-3) (-2))
    ((DerivedCategory.homologyFunctor _ (-2)).map T₁r.mor₁)
    ((DerivedCategory.homologyFunctor _ (-2)).map T₁r.mor₂)
    (DerivedCategory.HomologySequence.δ T₁r (-2) (-1))
    ((DerivedCategory.homologyFunctor _ (-1)).map T₁r.mor₁)
  let R₂ := ComposableArrows.mk₅
    (DerivedCategory.HomologySequence.δ T₂ (-3) (-2))
    ((DerivedCategory.homologyFunctor _ (-2)).map T₂.mor₁)
    ((DerivedCategory.homologyFunctor _ (-2)).map T₂.mor₂)
    (DerivedCategory.HomologySequence.δ T₂ (-2) (-1))
    ((DerivedCategory.homologyFunctor _ (-1)).map T₂.mor₁)
  have e₀ : R₁.map' 0 1 = DerivedCategory.HomologySequence.δ T₁r (-3) (-2) := by
    dsimp [R₁]
  have e₁ : R₁.map' 1 2 =
      (DerivedCategory.homologyFunctor _ (-2)).map T₁r.mor₁ := by
    dsimp [R₁]
  have e₂ : R₁.map' 2 3 =
      (DerivedCategory.homologyFunctor _ (-2)).map T₁r.mor₂ := by
    dsimp [R₁]
  have e₃ : R₁.map' 3 4 = DerivedCategory.HomologySequence.δ T₁r (-2) (-1) := by
    dsimp [R₁]
  have e₄ : R₁.map' 4 5 =
      (DerivedCategory.homologyFunctor _ (-1)).map T₁r.mor₁ := by
    dsimp [R₁]
  have e₀' : R₂.map' 0 1 = DerivedCategory.HomologySequence.δ T₂ (-3) (-2) := by
    dsimp [R₂]
  have e₁' : R₂.map' 1 2 =
      (DerivedCategory.homologyFunctor _ (-2)).map T₂.mor₁ := by
    dsimp [R₂]
  have e₂' : R₂.map' 2 3 =
      (DerivedCategory.homologyFunctor _ (-2)).map T₂.mor₂ := by
    dsimp [R₂]
  have e₃' : R₂.map' 3 4 = DerivedCategory.HomologySequence.δ T₂ (-2) (-1) := by
    dsimp [R₂]
  have e₄' : R₂.map' 4 5 =
      (DerivedCategory.homologyFunctor _ (-1)).map T₂.mor₁ := by
    dsimp [R₂]
  have hR₁ : R₁.Exact := {
    zero := by
      intro i hi
      have hi4 : i ≤ 3 := by omega
      interval_cases i
      · rw [e₀, e₁]
        exact DerivedCategory.HomologySequence.δ_comp T₁r hT₁r (-3) (-2) (by omega)
      · rw [e₁, e₂, ← CategoryTheory.Functor.map_comp,
          Pretriangulated.comp_distTriang_mor_zero₁₂ _ hT₁r, Functor.map_zero]
      · rw [e₂, e₃]
        exact DerivedCategory.HomologySequence.comp_δ T₁r hT₁r (-2) (-1) (by omega)
      · rw [e₃, e₄]
        exact DerivedCategory.HomologySequence.δ_comp T₁r hT₁r (-2) (-1) (by omega)
    exact := by
      intro i hi
      have hi4 : i ≤ 3 := by omega
      interval_cases i <;>
        first
        | exact DerivedCategory.HomologySequence.exact₁ T₁r hT₁r (-3) (-2) (by omega)
        | exact DerivedCategory.HomologySequence.exact₂ T₁r hT₁r (-2)
        | exact DerivedCategory.HomologySequence.exact₃ T₁r hT₁r (-2) (-1) (by omega)
        | exact DerivedCategory.HomologySequence.exact₁ T₁r hT₁r (-2) (-1) (by omega) }
  have hR₂ : R₂.Exact := {
    zero := by
      intro i hi
      have hi4 : i ≤ 3 := by omega
      interval_cases i
      · rw [e₀', e₁']
        exact DerivedCategory.HomologySequence.δ_comp T₂ hT₂ (-3) (-2) (by omega)
      · rw [e₁', e₂', ← CategoryTheory.Functor.map_comp,
          Pretriangulated.comp_distTriang_mor_zero₁₂ _ hT₂, Functor.map_zero]
      · rw [e₂', e₃']
        exact DerivedCategory.HomologySequence.comp_δ T₂ hT₂ (-2) (-1) (by omega)
      · rw [e₃', e₄']
        exact DerivedCategory.HomologySequence.δ_comp T₂ hT₂ (-2) (-1) (by omega)
    exact := by
      intro i hi
      have hi4 : i ≤ 3 := by omega
      interval_cases i <;>
        first
        | exact DerivedCategory.HomologySequence.exact₁ T₂ hT₂ (-3) (-2) (by omega)
        | exact DerivedCategory.HomologySequence.exact₂ T₂ hT₂ (-2)
        | exact DerivedCategory.HomologySequence.exact₃ T₂ hT₂ (-2) (-1) (by omega)
        | exact DerivedCategory.HomologySequence.exact₁ T₂ hT₂ (-2) (-1) (by omega) }
  let φ : R₁ ⟶ R₂ := ComposableArrows.homMk₅ (f := R₁) (g := R₂)
    ((DerivedCategory.homologyFunctor _ (-3)).map (morphism⟦1⟧'))
    ((DerivedCategory.homologyFunctor _ (-2)).map rel.morphism)
    ((DerivedCategory.homologyFunctor _ (-2)).map (𝟙 _))
    ((DerivedCategory.homologyFunctor _ (-2)).map (morphism⟦1⟧'))
    ((DerivedCategory.homologyFunctor _ (-1)).map rel.morphism)
    ((DerivedCategory.homologyFunctor _ (-1)).map (𝟙 _))
    (by rw [e₀, e₀']; exact (hwnat (-3)).symm)
    (by rw [e₁, e₁', hT₁r₁, hT₂₁, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id];
        exact CategoryTheory.Category.comp_id _)
    (by rw [e₂, e₂', hT₁r₂, hT₂₂]; simp only [CategoryTheory.Functor.map_id,
        ← CategoryTheory.Functor.map_comp, comm_out];
        exact (CategoryTheory.Category.id_comp _).symm)
    (by rw [e₃, e₃']; exact (hwnat (-2)).symm)
    (by rw [e₄, e₄', hT₁r₁, hT₂₁, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id];
        exact CategoryTheory.Category.comp_id _)
  have ea2 : ComposableArrows.app' φ 2 =
      (DerivedCategory.homologyFunctor _ (-2)).map (𝟙 _) := rfl
  have ea3 : ComposableArrows.app' φ 3 =
      (DerivedCategory.homologyFunctor _ (-2)).map (morphism⟦1⟧') := rfl
  have ea4 : ComposableArrows.app' φ 4 =
      (DerivedCategory.homologyFunctor _ (-1)).map rel.morphism := rfl
  have ea5 : ComposableArrows.app' φ 5 =
      (DerivedCategory.homologyFunctor _ (-1)).map (𝟙 _) := rfl
  -- `Epi (H⁻¹ morphism)` from the epi four-lemma at positions `2,3,4,5`
  have hepi13 : Epi (ComposableArrows.app' φ 3) := by
    apply CategoryTheory.Abelian.epi_of_epi_of_epi_of_mono''
      (show (2 : ℕ) + 3 ≤ 5 by omega) hR₁ hR₂ φ 2 3 4 5 rfl rfl rfl rfl
    · rw [ea2, CategoryTheory.Functor.map_id]; infer_instance
    · rw [ea4]; exact rel.epiHMinus1
    · rw [ea5, CategoryTheory.Functor.map_id]; infer_instance
  -- transfer from `H⁻² (morphism⟦1⟧')` to `H⁻¹ (morphism)` via `shiftIso`
  have h001 : (1 : ℤ) + (-2) = -1 := by omega
  let F₀ := DerivedCategory.homologyFunctor C 0
  have hnat := Functor.shiftIso_hom_naturality F₀ 1 (-2) (-1) h001 morphism
  have hnat' : (DerivedCategory.homologyFunctor _ (-2)).map
        ((shiftFunctor _ (1 : ℤ)).map morphism) ≫
          (F₀.shiftIso 1 (-2) (-1) h001).hom.app _ =
        (F₀.shiftIso 1 (-2) (-1) h001).hom.app _ ≫
          (DerivedCategory.homologyFunctor _ (-1)).map morphism :=
    hnat
  rw [ea3] at hepi13
  have h1 : Epi ((DerivedCategory.homologyFunctor _ (-2)).map
      ((shiftFunctor _ (1 : ℤ)).map morphism) ≫
        (F₀.shiftIso 1 (-2) (-1) h001).hom.app _) :=
    (epi_comp_iff_of_epi _ _).mpr inferInstance
  rw [hnat'] at h1
  exact (epi_comp_iff_of_epi _ _).mp h1

end HodgeAtoms.Stack
