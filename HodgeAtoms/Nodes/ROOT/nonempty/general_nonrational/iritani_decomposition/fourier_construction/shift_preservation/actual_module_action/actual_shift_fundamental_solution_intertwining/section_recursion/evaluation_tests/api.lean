module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.evaluation_tests
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.evaluation_tests
public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory
namespace HodgeAtoms
local notation "SpecC" => Spec (CommRingCat.of ℂ)

variable {Y F P : Scheme.{0}} {Ω : Y.Modules}
    {i : Fin 2 → (F ⟶ Y)} {K : F.Modules}
    {l : ∀ m, K ⟶ (Scheme.Modules.pullback (i m)).obj Ω}
    {x : SpecC ⟶ F} {c : P ⟶ Y} {z : Fin 2 → (SpecC ⟶ P)}

/-- Construct the two marked tests by lifting every functional. -/
theorem seidelEvaluationTests.intro (lift :
  ∀ (h : ∀ m, x ≫ i m = z m ≫ c)
    (φ : (Scheme.Modules.pullback x).obj K ⟶ 𝟙_ (SpecC).Modules),
    ∃ y : (Scheme.Modules.pullback c).obj Ω ⟶ 𝟙_ P.Modules,
      (∑ m : Fin 2, (Scheme.Modules.pullback x).map (l m) ≫
        (Scheme.Modules.pullbackComp x (i m)).hom.app Ω ≫
        (Scheme.Modules.pullbackCongr (h m)).hom.app Ω ≫
        (Scheme.Modules.pullbackComp (z m) c).inv.app Ω ≫
        (Scheme.Modules.pullback (z m)).map y ≫
        (Scheme.Modules.pullbackObjUnitIso (z m)).hom) = φ) :
    seidelEvaluationTests Ω i K l x c z := lift

/-- Evaluate the two marked tests on a functional. -/
theorem seidelEvaluationTests.apply (test : seidelEvaluationTests Ω i K l x c z) :
  ∀ (h : ∀ m, x ≫ i m = z m ≫ c)
    (φ : (Scheme.Modules.pullback x).obj K ⟶ 𝟙_ (SpecC).Modules),
    ∃ y : (Scheme.Modules.pullback c).obj Ω ⟶ 𝟙_ P.Modules,
      (∑ m : Fin 2, (Scheme.Modules.pullback x).map (l m) ≫
        (Scheme.Modules.pullbackComp x (i m)).hom.app Ω ≫
        (Scheme.Modules.pullbackCongr (h m)).hom.app Ω ≫
        (Scheme.Modules.pullbackComp (z m) c).inv.app Ω ≫
        (Scheme.Modules.pullback (z m)).map y ≫
        (Scheme.Modules.pullbackObjUnitIso (z m)).hom) = φ := test

end HodgeAtoms
