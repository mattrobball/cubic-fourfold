module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.evaluation_tests.api
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory Limits
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option backward.isDefEq.respectTransparency false

variable {F : Scheme.{0}} {J : Type} [Fintype J] {K R : F.Modules}
  {V : J → F.Modules} (r : ∀ j, K ⟶ V j)

/-- Sum equivariant arrows from the moving blocks and the fixed block. -/
theorem seidelMarkedSumAction {N : F.Modules} (τ : K ⟶ K) (Φ : N ⟶ N)
    (L : ∀ j, V j ⟶ V j) (hr : ∀ j, τ ≫ r j = r j ≫ L j)
    (l : ∀ j, V j ⟶ N) (b : R ⟶ N)
    (hl : ∀ j, L j ≫ l j ≫ Φ = l j) (hb : b ≫ Φ = b) :
    let a : K ⊞ R ⟶ N := biprod.fst ≫ (∑ j, r j ≫ l j) + biprod.snd ≫ b
    biprod.map τ (𝟙 R) ≫ a ≫ Φ = a := by
  intro a
  have he : τ ≫ (∑ j, r j ≫ l j) ≫ Φ = ∑ j, r j ≫ l j := by
    rw [Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Category.assoc, ← Category.assoc τ, hr, Category.assoc, hl]
  unfold a
  rw [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, Category.assoc,
    biprod.map_fst_assoc, biprod.map_snd_assoc, he, hb, Category.id_comp]

open Scheme.Modules

/-- Solving all component tests with a single section solves the test
for the sum of the marked arrows. -/
theorem seidelMarkedSumTests {Y P : Scheme.{0}} (Ω : Y.Modules)
    (i : Fin 2 → (F ⟶ Y)) (x : S ⟶ F) (c : P ⟶ Y) (z : Fin 2 → (S ⟶ P))
    (q : ∀ j, V j ⟶ K) (hr : ∑ j, r j ≫ q j = 𝟙 _)
    (l : ∀ m j, V j ⟶ (Scheme.Modules.pullback (i m)).obj Ω)
    (b : ∀ m, R ⟶ (Scheme.Modules.pullback (i m)).obj Ω)
    (lift : ∀ (h : ∀ m, x ≫ i m = z m ≫ c)
        (φ : ∀ j, (Scheme.Modules.pullback x).obj (V j) ⟶ 𝟙_ (S).Modules)
        (ψ : (Scheme.Modules.pullback x).obj R ⟶ 𝟙_ (S).Modules),
      ∃ y : (Scheme.Modules.pullback c).obj Ω ⟶ 𝟙_ P.Modules,
      let d := fun m => (Scheme.Modules.pullbackComp x (i m)).hom.app Ω ≫
        (pullbackCongr (h m)).hom.app Ω ≫
        (Scheme.Modules.pullbackComp (z m) c).inv.app Ω ≫
        (Scheme.Modules.pullback (z m)).map y ≫ (pullbackObjUnitIso (z m)).hom
      (∀ j, ∑ m, (Scheme.Modules.pullback x).map (l m j) ≫ d m = φ j) ∧
      (∑ m, (Scheme.Modules.pullback x).map (b m) ≫ d m) = ψ) :
    seidelEvaluationTests Ω i (K ⊞ R)
      (fun m => biprod.fst ≫ (∑ j, r j ≫ l m j) + biprod.snd ≫ b m) x c z := by
  apply seidelEvaluationTests.intro
  intro h φ
  let T := Scheme.Modules.pullback x
  obtain ⟨y, hl, hb⟩ := lift h (fun j => T.map (q j ≫ biprod.inl) ≫ φ)
    (T.map biprod.inr ≫ φ)
  refine ⟨y, ?_⟩
  let d := fun m => (Scheme.Modules.pullbackComp x (i m)).hom.app Ω ≫
    (pullbackCongr (h m)).hom.app Ω ≫
    (Scheme.Modules.pullbackComp (z m) c).inv.app Ω ≫
    (Scheme.Modules.pullback (z m)).map y ≫ (pullbackObjUnitIso (z m)).hom
  change (∑ m, T.map (biprod.fst ≫ (∑ j, r j ≫ l m j) + biprod.snd ≫ b m) ≫ d m) = φ
  have he : (∑ m, T.map (∑ j, r j ≫ l m j) ≫ d m) = T.map biprod.inl ≫ φ := by
    simp only [Functor.map_sum, Functor.map_comp, Preadditive.sum_comp, Category.assoc]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      ext j
      rw [← Preadditive.comp_sum, hl j, ← Category.assoc, ← T.map_comp, ← Category.assoc]
    rw [← Preadditive.sum_comp, ← Functor.map_sum, ← Preadditive.sum_comp, hr, Category.id_comp]
  simp only [Functor.map_add, Functor.map_comp, Preadditive.add_comp, Category.assoc,
    Finset.sum_add_distrib]
  rw [← Preadditive.comp_sum, ← Preadditive.comp_sum, he, hb,
    ← Category.assoc, ← Category.assoc, ← Preadditive.add_comp, ← T.map_comp, ← T.map_comp,
    ← T.map_add, biprod.total, T.map_id, Category.id_comp]

end HodgeAtoms
