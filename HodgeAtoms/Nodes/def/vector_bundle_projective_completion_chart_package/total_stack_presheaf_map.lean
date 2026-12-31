module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map_public.totalStackPresheafLift
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.AlgebraicGeometry.Stack.Basic
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Bicategory TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι cartesianLift)

namespace HodgeAtoms.Stack

universe u v₀ u₀

attribute [local instance] CategoryTheory.uliftCategory

variable {C : Type u₀} [Category.{v₀} C]






/-- The base part of the component map on fibre arrows is the map induced by `p`. -/
theorem totalStackPresheafLift_app_map {Y X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{u, u + 1}}
    (p : Y ⟶ X)
    (F : X.CoGrothendieckᵒᵖ ⥤ Type u)
    (s : ∀ y : Y.CoGrothendieck, F.obj (op ((Pseudofunctor.CoGrothendieck.map p).obj y)))
    (hs : ∀ {y' y : Y.CoGrothendieck} (f : y' ⟶ y),
      s y' = F.map ((Pseudofunctor.CoGrothendieck.map p).map f).op (s y))
    (b : LocallyDiscrete Cᵒᵖ) {v w : (Y.obj b : Type _)} (f : v ⟶ w) :
    (((totalStackPresheafLift p F s hs).app b).toFunctor.map f).base =
      (p.app b).toFunctor.map f := by
  rfl



set_option backward.isDefEq.respectTransparency false in
/-- Projecting the total stack of a presheaf forgets the lifted section and recovers `p`. -/
theorem totalStackPresheafLift_proj
    {Y X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{u, u + 1}}
    (p : Y ⟶ X)
    (F : X.CoGrothendieckᵒᵖ ⥤ Type u)
    (s : ∀ y : Y.CoGrothendieck, F.obj (op ((Pseudofunctor.CoGrothendieck.map p).obj y)))
    (hs : ∀ {y' y : Y.CoGrothendieck} (f : y' ⟶ y),
      s y' = F.map ((Pseudofunctor.CoGrothendieck.map p).map f).op (s y)) :
    totalStackPresheafLift p F s hs ≫
      totalStackProj (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F) = p := by
  let L := totalStackPresheafLift p F s hs
  let Q := totalStackProj (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F)
  have happ : ∀ T, (L ≫ Q).app T = p.app T := by
    intro T
    rw [Pseudofunctor.StrongTrans.comp_app]
    apply Cat.Hom.ext
    dsimp [L, Q, totalStackPresheafLift, totalStackProj, totalStackPresheafLiftFiber]
    rfl
  have hnat : ∀ {a b} (u : a ⟶ b), (L ≫ Q).naturality u = p.naturality u := by
    intro a b u
    apply Iso.ext
    apply Cat.Hom₂.ext
    ext v
    rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app]
    dsimp [L, Q, totalStackPresheafLift, totalStackProj]
    simp only [Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans,
      NatIso.ofComponents_hom_app, Iso.refl_hom,
      Pseudofunctor.CoGrothendieck.forget_map, Category.comp_id]
    rfl
  have hfields : ∀ (A B : Y ⟶ X),
      (∀ T, A.app T = B.app T) →
      (∀ {a b} (u : a ⟶ b), HEq (A.naturality u) (B.naturality u)) → A = B := by
    intro A B hA hB
    cases A with | mk app₁ nat₁ nn₁ ni₁ nc₁ =>
    cases B with | mk app₂ nat₂ nn₂ ni₂ nc₂ =>
    have happ' : app₁ = app₂ := funext fun T => hA T
    subst happ'
    congr 1
    funext a b u
    exact eq_of_heq (hB u)
  exact hfields (L ≫ Q) p happ (fun {_ _} u => heq_of_eq (hnat u))

end HodgeAtoms.Stack
