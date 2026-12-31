module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
import Mathlib.Tactic.IntervalCases

public section

open CategoryTheory Pretriangulated Limits DerivedCategory HomologySequence

universe u v

namespace HodgeAtoms.Stack

/-- A relative obstruction map induces an isomorphism on degree zero
of the fibers over any common third object. -/
theorem isoH0_of_changeBase {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]
    {A G L M Z : DerivedCategory C} {l : A ⟶ G} {c : L ⟶ M}
    {ψ : G ⟶ M} {k : M ⟶ Z} {z : Z ⟶ A⟦(1 : ℤ)⟧} {m : Z ⟶ L⟦(1 : ℤ)⟧}
    (top : Triangle.mk l (ψ ≫ k) z ∈ distTriang _)
    (bot : Triangle.mk c k m ∈ distTriang _)
    (hi : IsIso ((homologyFunctor C 0).map ψ))
    (he : Epi ((homologyFunctor C (-1)).map ψ)) :
    ∃ ρ : A ⟶ L, ρ ≫ c = l ≫ ψ ∧ z ≫ ρ⟦(1 : ℤ)⟧' = m ∧
      IsIso ((homologyFunctor C 0).map ρ) := by
  obtain ⟨ρ, h, e⟩ := complete_distinguished_triangle_morphism₁ _ _ top bot ψ (𝟙 Z)
    (Category.comp_id _)
  change l ≫ ψ = ρ ≫ c at h
  change z ≫ ρ⟦(1 : ℤ)⟧' = 𝟙 Z ≫ m at e
  refine ⟨ρ, h.symm, e.trans (Category.id_comp _), ?_⟩
  let H := homologyFunctor C (-1)
  let F := homologyFunctor C 0
  let row (T : Triangle (DerivedCategory C)) :=
    ComposableArrows.mk₄ (H.map T.mor₂) (δ T (-1) 0) (F.map T.mor₁) (F.map T.mor₂)
  have ex (T : Triangle (DerivedCategory C)) (hT : T ∈ distTriang _) : (row T).Exact := by
    refine { zero := ?_, exact := ?_ }
    · intro i hi'
      have : i ≤ 2 := by omega
      interval_cases i
      · exact comp_δ T hT (-1) 0
      · exact δ_comp T hT (-1) 0
      · change F.map T.mor₁ ≫ F.map T.mor₂ = 0
        rw [← F.map_comp, comp_distTriang_mor_zero₁₂ _ hT, F.map_zero]
    · intro i hi'
      have : i ≤ 2 := by omega
      interval_cases i
      · exact exact₃ T hT (-1) 0
      · exact exact₁ T hT (-1) 0
      · exact exact₂ T hT 0
  let R := Triangle.mk l (ψ ≫ k) z
  let S := Triangle.mk c k m
  have eq : δ R (-1) 0 ≫ F.map ρ = H.map (𝟙 Z) ≫ δ S (-1) 0 := by
    change δ R (-1) 0 ≫ (F.shift 0).map ρ = (F.shift (-1)).map (𝟙 Z) ≫ δ S (-1) 0
    dsimp only [δ, F]
    rw [← Functor.shiftMap_comp' (homologyFunctor C 0) (𝟙 Z) S.mor₃ (-1) 0 _,
      ← Functor.shiftMap_comp (homologyFunctor C 0) R.mor₃ ρ (-1) 0 _]
    exact congrArg (fun f => (homologyFunctor C 0).shiftMap f (-1) 0 (by decide)) e
  let f : row R ⟶ row S := ComposableArrows.homMk₄
    (H.map ψ) (H.map (𝟙 Z)) (F.map ρ) (F.map ψ) (F.map (𝟙 Z))
    (show H.map (ψ ≫ k) ≫ H.map (𝟙 Z) = H.map ψ ≫ H.map k by simp)
    eq
    (show F.map l ≫ F.map ψ = F.map ρ ≫ F.map c by rw [← F.map_comp, h, F.map_comp])
    (show F.map (ψ ≫ k) ≫ F.map (𝟙 Z) = F.map ψ ≫ F.map k by simp)
  exact Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono (ex _ top) (ex _ bot) f he
    (show IsIso (H.map (𝟙 Z)) by infer_instance) hi
    (show Mono (F.map (𝟙 Z)) by infer_instance)

end HodgeAtoms.Stack
