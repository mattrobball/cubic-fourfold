module

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands_public.SplitTorusWeightProjectorSplitting
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.«def».stack_layer.relative_obstruction_theory_of_two_term_morphism
import HodgeAtoms.Nodes.«def».stack_layer.relative_obstruction_theory_of_two_term_morphism.api

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

/-- On the ordering cover, the absolute resolution is a splitting of the
pullback of the weight-zero projector. Its arrow is the restriction of the
pulled-back arrow followed by cotangent descent. -/
theorem bigJFixed_ordered_retract
    {X B Q : StackInGroupoids.{0}}
    {hX : IsDeligneMumford X} {hQ : IsDeligneMumford Q} {hB : IsAlgebraicStack B}
    {p : StackInGroupoids.Hom X B} {q : StackInGroupoids.Hom Q B}
    (j : StackInGroupoids.Hom Q X)
    (e : (j ≫ p : Q.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ q ≫ 𝟙 B.toSchPseudofunctor)
    {r : ℕ} {K : DerivedCategory (DifferentialStackModules X)}
    {proj : TauCeti.SplitTorus.characterGroup (Fin r) → (K ⟶ K)}
    (W : SplitTorusWeightProjectorSplitting r hX K proj)
    (L : GlobalTwoTermPresentation X hX (W.summand 1))
    (A : RelativeDmCotangentPresentation p)
    (φ : K ⟶ A.cotangentObject hX hB)
    (E : RelativePerfectObstructionTheory q hQ hB)
    (h₀ : IsIso ((DerivedCategory.homologyFunctor _ 0).map ((W.split 1).i ≫ φ)))
    (h₁ : Epi ((DerivedCategory.homologyFunctor _ (-1)).map ((W.split 1).i ≫ φ)))
    (hc : (@relativeObstructionTheoryOfTwoTermMorphism _ _ _ hX hB A _ L
      ((W.split 1).i ≫ φ) h₀ h₁).IsBaseChangeCompatible E j (𝟙 B.toSchPseudofunctor) e) :
    ∃ P : Retract (DerivedCategory.Q.obj E.resolution) ((dmStackDerivedPullback j hX hQ).obj K),
      P.r ≫ P.i = (dmStackDerivedPullback j hX hQ).map (proj 1) ∧
      E.morphism = P.i ≫ (dmStackDerivedPullback j hX hQ).map φ ≫
        (RelativeDmCotangentDescent hX hQ hB hB p q j (𝟙 B.toSchPseudofunctor) e A E.presentation).val := by
  obtain ⟨α, hα⟩ := hc
  let F := dmStackDerivedPullback j hX hQ
  refine relativeObstructionTheoryOfTwoTermMorphism_induction hX hB A L ((W.split 1).i ≫ φ)
    (fun C M ψ => ∀ γ : F.obj M ≅ DerivedCategory.Q.obj E.resolution,
      γ.hom ≫ E.morphism = F.map ψ ≫
        (RelativeDmCotangentDescent hX hQ hB hB p q j (𝟙 B.toSchPseudofunctor) e C E.presentation).val →
      ∃ P : Retract (DerivedCategory.Q.obj E.resolution) (F.obj K),
        P.r ≫ P.i = F.map (proj 1) ∧ E.morphism = P.i ≫ F.map φ ≫
          (RelativeDmCotangentDescent hX hQ hB hB p q j (𝟙 B.toSchPseudofunctor) e A E.presentation).val)
    ?_ α hα
  intro M m γ hγ
  let β := γ.symm ≪≫ F.mapIso m
  let P := β.retract.trans ((W.split 1).map F)
  refine ⟨P, ?_, ?_⟩
  · change (F.map (W.split 1).r ≫ β.inv) ≫ β.hom ≫ F.map (W.split 1).i = F.map (proj 1)
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← F.map_comp, W.split_r_i]
  · change E.morphism = (β.hom ≫ F.map (W.split 1).i) ≫ F.map φ ≫ _
    rw [← γ.inv_hom_id_assoc E.morphism, hγ]
    simp only [β, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, F.map_comp, Category.assoc]

end HodgeAtoms.Stack
