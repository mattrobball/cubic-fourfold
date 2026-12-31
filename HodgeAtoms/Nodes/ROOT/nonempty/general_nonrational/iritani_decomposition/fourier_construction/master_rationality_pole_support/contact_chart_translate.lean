module

public import HodgeAtoms.Nodes.Concepts.torus_postcomp_preserves_fibre_degree.target_action_first_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_spaces

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open Limits MonoidalCategory
theorem contact_chart_translate {S : Scheme.{0}} (G : Grp (Over S)) (X : Over S)
    [ModObj G.X X] {V : Over S} {D R : Scheme.{0}} (g : V ⟶ G.X)
    (k : R ⟶ D) (m₁ m₂ : D ⟶ pullback X.hom V.hom)
    (h : m₁ ≫ ((TargetPresheafAction.ofModObj G X).act V 1).hom =
      m₂ ≫ ((TargetPresheafAction.ofModObj G X).act V g).hom) :
    ∃ u : R ⟶ (G.X ⊗ X).left,
      u ≫ (CartesianMonoidalCategory.fst G.X X).left = k ≫ m₂ ≫ pullback.snd X.hom V.hom ≫ g.left ∧
      u ≫ (ModObj.smul (M := G.X) (X := X)).left = k ≫ m₁ ≫ pullback.fst X.hom V.hom ∧
      u ≫ (CartesianMonoidalCategory.snd G.X X).left = k ≫ m₂ ≫ pullback.fst X.hom V.hom := by
  let P : Over S := Over.mk (pullback.snd X.hom V.hom ≫ V.hom)
  let q : P ⟶ V := Over.homMk (pullback.snd X.hom V.hom)
  let y : P ⟶ X := Over.homMk (pullback.fst X.hom V.hom) pullback.condition
  let p := CartesianMonoidalCategory.lift (q ≫ g) y
  refine ⟨k ≫ m₂ ≫ p.left, ?_, ?_, ?_⟩
  · simp only [Category.assoc]
    exact congrArg (fun t => k ≫ m₂ ≫ t) (congrArg Over.Hom.left
      (CartesianMonoidalCategory.lift_fst (q ≫ g) y))
  · rw [TargetPresheafAction.act_one, Category.comp_id] at h
    rw [h, Category.assoc, Category.assoc, Category.assoc, ofModObj_act_fst]
    rfl
  · simp only [Category.assoc]
    exact congrArg (fun t => k ≫ m₂ ≫ t) (congrArg Over.Hom.left
      (CartesianMonoidalCategory.lift_snd (q ≫ g) y))

end HodgeAtoms.Stack
