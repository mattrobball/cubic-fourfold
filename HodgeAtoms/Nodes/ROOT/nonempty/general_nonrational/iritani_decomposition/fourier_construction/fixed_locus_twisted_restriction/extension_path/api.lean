module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.extension_path
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.extension_path

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Expand the condition of being on the way to the total object. -/
theorem bigJFixed_extension_path_iff (good : C → Prop) {X Z : C} {n : ℕ} (Pi : Fin (n + 1) → C)
    (mi : ∀ i, Pi i ⟶ X⟦(1 : ℤ)⟧) {G₀ : C} (p₀ : X ⟶ G₀) (w₀ : Z ⟶ G₀) {G P : C}
    (p : X ⟶ G) (t : G ⟶ P) (w : Z ⟶ G) (d : P ⟶ ⨁ Pi) :
    bigJFixed_extension_path good Pi mi p₀ w₀ p t w d ↔
  ∀ (E : C), good E → ∀ (e : E ⟶ X⟦(1 : ℤ)⟧) (U : C) (i : G ⟶ U) (v : U ⟶ E)
    (u : U ⟶ P ⊞ E) (y : P ⊞ E ⟶ X⟦(1 : ℤ)⟧),
    Triangle.mk i v (e ≫ p⟦(1 : ℤ)⟧') ∈ distTriang C →
    Triangle.mk (p ≫ i) u y ∈ distTriang C → i ≫ u = t ≫ biprod.inl →
    ∀ (R Y : C) (pc : X ⟶ R) (tc : R ⟶ Y) (dc : Y ⟶ X⟦(1 : ℤ)⟧),
    Triangle.mk pc tc dc ∈ distTriang C → ∀ (c₀ : G₀ ⟶ R), p₀ ≫ c₀ = pc →
    ∀ (v₀ : R ⟶ (⨁ fun j : Fin n => Pi j.succ) ⊞ E),
    Triangle.mk c₀ v₀ (biprod.desc (biproduct.desc fun j : Fin n => mi j.succ) e ≫
      p₀⟦(1 : ℤ)⟧') ∈ distTriang C →
    ∃ (C' : U ⟶ R) (J : (⨁ Pi) ⊞ E ≅ Y), (p ≫ i) ≫ C' = pc ∧ (w ≫ i) ≫ C' = w₀ ≫ c₀ ∧
      C' ≫ tc = u ≫ biprod.map d (𝟙 E) ≫ J.hom ∧
      biprod.map d (𝟙 E) ≫ J.hom ≫ dc = y ∧
      ∀ j : Fin n, ∃ h : X⟦(1 : ℤ)⟧ ⟶ X⟦(1 : ℤ)⟧,
        biproduct.ι Pi j.succ ≫ biprod.inl ≫ J.hom ≫ dc = mi j.succ ≫ h := Iff.rfl

end HodgeAtoms.Stack
