module

public import Mathlib.Data.Complex.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory
namespace HodgeAtoms
local notation "SpecC" => Spec (CommRingCat.of ℂ)

/-- The two marked cotangent arrows detect all linear functionals on a
chosen bundle by restricting a single section along the entire curve. -/
def seidelEvaluationTests {Y F P : Scheme.{0}} (Ω : Y.Modules)
    (i : Fin 2 → (F ⟶ Y)) (K : F.Modules)
    (l : ∀ m, K ⟶ (Scheme.Modules.pullback (i m)).obj Ω)
    (x : SpecC ⟶ F) (c : P ⟶ Y) (z : Fin 2 → (SpecC ⟶ P)) : Prop :=
  ∀ (h : ∀ m, x ≫ i m = z m ≫ c)
    (φ : (Scheme.Modules.pullback x).obj K ⟶ 𝟙_ (SpecC).Modules),
    ∃ y : (Scheme.Modules.pullback c).obj Ω ⟶ 𝟙_ P.Modules,
      (∑ m : Fin 2, (Scheme.Modules.pullback x).map (l m) ≫
        (Scheme.Modules.pullbackComp x (i m)).hom.app Ω ≫
        (Scheme.Modules.pullbackCongr (h m)).hom.app Ω ≫
        (Scheme.Modules.pullbackComp (z m) c).inv.app Ω ≫
        (Scheme.Modules.pullback (z m)).map y ≫
        (Scheme.Modules.pullbackObjUnitIso (z m)).hom) = φ
end HodgeAtoms
