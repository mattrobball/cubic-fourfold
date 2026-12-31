module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_over_base
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_zero_section.api
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws.api

public noncomputable section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans

universe vc uc w

namespace HodgeAtoms.Stack

variable {C : Type uc} [Category.{vc} C]
  (R : Cᵒᵖ ⥤ CommRingCat.{w})
  (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1})

variable {R X}
  {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}
  {J : GrothendieckTopology X.CoGrothendieck}
  {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R)}
  (L : StructureSheafLinearPicardStack J ⟨(Pseudofunctor.CoGrothendieck.forget X).op ⋙ R, hR⟩ P)

/-- The zero section followed by the total projection is the identity. -/
@[blueprint "normal_sheaf_action_model_comparison_zero_over"]
theorem scalarZeroSection_vcomp_totalStackProj_eq_id :
    scalarZeroSection L ≫ totalStackProj P = 𝟙 X := by
  have happ : ∀ T, (scalarZeroSection L ≫ totalStackProj P).app T =
      ((𝟙 X : X ⟶ X).app T) := by
    intro T
    apply Cat.Hom.ext
    simp only [Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor]
    refine CategoryTheory.Functor.hext (fun x => rfl) ?_
    intro x y k
    exact heq_of_eq (show ((totalStackProj P).app T).toFunctor.map
        (((scalarZeroSection L).app T).toFunctor.map k) = k from by
      rw [scalarZeroSection_map]
      exact totalStackProj_app_map T _)
  have hnat : ∀ {a b} (u : a ⟶ b),
      (scalarZeroSection L ≫ totalStackProj P).naturality u =
        ((𝟙 X : X ⟶ X).naturality u) := by
    intro a b u
    apply Iso.ext
    apply Cat.Hom₂.ext
    ext x
    simp only [Pseudofunctor.StrongTrans.comp_naturality_hom_app, totalStackProj_app_map]
    rfl
  have hfields : ∀ (F G : X ⟶ X),
      (∀ T, F.app T = G.app T) →
      (∀ {a b} (u : a ⟶ b), HEq (F.naturality u) (G.naturality u)) → F = G := by
    intro F G hF hG
    cases F with | mk app₁ nat₁ nn₁ ni₁ nc₁ =>
    cases G with | mk app₂ nat₂ nn₂ ni₂ nc₂ =>
    have happ' : app₁ = app₂ := funext fun T => hF T
    subst happ'
    congr 1
    funext a b u
    exact eq_of_heq (hG u)
  exact hfields _ _ happ (fun {a b} u => heq_of_eq (hnat u))

/-- The native scalar action followed by the total projection is the second
projection followed by the total projection. -/
@[blueprint "normal_sheaf_action_model_comparison_action_over"]
theorem scalarInducedAction_vcomp_totalStackProj :
    (scalarInducedTotalStackAffineLineAction L).1 ≫ totalStackProj P =
      TauCeti.Stack.twoFiberProduct.snd.{w + 1, w, vc, uc} (scalarProdSnd R X)
        (totalStackProj P) ≫ totalStackProj P :=
  (nativeScalarAction_over L).1

end HodgeAtoms.Stack
