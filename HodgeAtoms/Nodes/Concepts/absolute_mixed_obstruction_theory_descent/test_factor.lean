module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows

import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.neutral_cone

public section
open CategoryTheory Opposite AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map)
namespace HodgeAtoms.Stack
universe u

set_option backward.isDefEq.respectTransparency false in
/-- A universal map from a section represents arrows into its target.
For tests over the base the representing scheme map is unique, has
the prescribed projections and distinguishes the marked arrows. -/
theorem uniqueTestOverFactor {S : Scheme.{u}}
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (L : Over S ⥤ F.CoGrothendieck)
    (d : L ⋙ Pseudofunctor.CoGrothendieck.forget F ≅ 𝟭 _)
    (hd : ∀ V, ∃ h, (d.hom.app V).left = eqToHom h)
    (U B : Over S) (p : U ⟶ B) (y : F.obj ⟨op B⟩)
    (ε : L.obj U ⟶ (⟨B, y⟩ : F.CoGrothendieck))
    (hε : ε.base = d.hom.app U ≫ p)
    (univ : ∀ W (f : L.obj W ⟶ (⟨B, y⟩ : F.CoGrothendieck)),
      ∃! g : W ⟶ U, L.map g ≫ ε = f)
    {T : Scheme.{u}} (a : T ⟶ S) (b : T ⟶ B.left)
    {V : Over S} (hV : V = Over.mk a)
    {z : F.CoGrothendieck} (r : z.base.left = T) (i : z ≅ L.obj V)
    (hi : ∃ h, (totalProj F).map i.hom = eqToHom h)
    {A : Type*} (k : A → (z ⟶ (⟨B, y⟩ : F.CoGrothendieck)))
    (hk : Function.Injective k) (hb : ∀ θ, (k θ).base.left = eqToHom r ≫ b) :
    let R := fun (θ : A) (x : T ⟶ U.left) => ∃ g : V ⟶ U,
      (∃ h, g.left = eqToHom h ≫ x) ∧ k θ = i.hom ≫ L.map g ≫ ε
    (∀ θ, ∃! x, R θ x) ∧
    (∀ θ x, R θ x → x ≫ U.hom = a ∧ x ≫ p.left = b) ∧
    (∀ θ φ x, R θ x → R φ x → θ = φ) := by
  subst V
  intro R
  have underlying (g : Over.mk a ⟶ U) (x : T ⟶ U.left)
      (h : ∃ e, g.left = eqToHom e ≫ x) : g.left = x := by
    obtain ⟨e, he⟩ := h
    exact he.trans (Category.id_comp x)
  refine ⟨fun θ => ?_, ?_, ?_⟩
  · obtain ⟨g, hg, hu⟩ := univ (Over.mk a) (i.inv ≫ k θ)
    refine ⟨g.left, ⟨g, ⟨rfl, (Category.id_comp _).symm⟩, ?_⟩, ?_⟩
    · rw [hg, i.hom_inv_id_assoc]
    · rintro x ⟨f, hf, he⟩
      have hfg := hu f (by rw [he, i.inv_hom_id_assoc])
      exact (underlying f x hf).symm.trans (congrArg CommaMorphism.left hfg)
  · rintro θ x ⟨g, hg, he⟩
    refine ⟨(congrArg (· ≫ U.hom) (underlying g x hg).symm).trans (Over.w g), ?_⟩
    have h := markedSectionProjection F L d hd U B p y ε hε i.hom hi g x hg r
    rw [← Category.assoc] at he
    apply (cancel_epi (eqToHom r)).mp
    exact h.symm.trans ((congrArg (fun m => m.base.left) he.symm).trans (hb θ))
  · rintro θ φ x ⟨f, hf, he⟩ ⟨g, hg, he'⟩
    have hfg : f = g := Over.OverMorphism.ext ((underlying f x hf).trans (underlying g x hg).symm)
    subst g
    exact hk (he.trans he'.symm)

end HodgeAtoms.Stack
