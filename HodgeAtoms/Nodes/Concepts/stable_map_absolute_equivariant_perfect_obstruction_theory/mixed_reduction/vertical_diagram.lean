module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.action_section_functor
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.action_diagram

public section

open CategoryTheory Opposite
open scoped Bicategory

universe r w z v u

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
/-- A vertical natural transformation of action sections above a base identification
lifts to the original diagrams. -/
theorem mixedDiagramVerticalIso {C : Type u} [Category.{v} C] {G : Cᵒᵖ ⥤ GrpCat.{r}}
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w,z}} {D : Type*} [Category* D]
    (A : CoherentGroupPresheafAction G F)
    (hF : ∀ U : Cᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (T U : D ⥤ F.CoGrothendieck)
    (g : T ⋙ Pseudofunctor.CoGrothendieck.forget F ≅ U ⋙ Pseudofunctor.CoGrothendieck.forget F)
    (hg : ∀ x, ∃ h, g.hom.app x = eqToHom h) :
    let J := actionSectionFunctor A hF
    ∀ (k : ∀ x, J.obj (op (U.obj x)) ⟶ J.obj (op (T.obj x))),
      (∀ x, ∃ h, (k x).base = eqToHom h) →
      (∀ {x y} (f : x ⟶ y), k y ≫ J.map (T.map f).op = J.map (U.map f).op ≫ k x) →
      ∃ j : T ≅ U, ∀ x, (j.hom.app x).base = g.hom.app x := by
  intro J k hk hn
  refine mixedActionDiagramIso A hF T U g k ?_ hn
  intro x
  obtain ⟨e, he⟩ := hg x
  obtain ⟨d, hd⟩ := hk x
  have hop : (g.hom.app x).op = eqToHom (congrArg op e.symm) := by
    rw [he, eqToHom_op]
  rw [hd, hop, eqToHom_map, eqToHom_trans, eqToHom_trans]
end HodgeAtoms
