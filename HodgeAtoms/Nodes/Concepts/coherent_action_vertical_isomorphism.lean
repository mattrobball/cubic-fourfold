module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber
public import HodgeAtoms.Nodes.def.stack_layer.coherent_group_presheaf_action
public import Mathlib.CategoryTheory.Bicategory.Grothendieck

@[expose] public noncomputable section

open CategoryTheory Opposite
open scoped Bicategory

namespace HodgeAtoms

universe u v w z r

set_option backward.isDefEq.respectTransparency false

/-- In the total action category a vertical arrow at a given test is invertible
whenever the fibre of the acted-on stack there is a groupoid. -/
@[blueprint "coherent_action_vertical_isomorphism"]
theorem coherentActionVerticalIsomorphism {C : Type u} [Category.{v} C]
    {G : Cᵒᵖ ⥤ GrpCat.{r}} {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w,z}}
    (A : CoherentGroupPresheafAction G F) (U : C) (hF : IsGroupoid (F.obj ⟨op U⟩))
    {x y : A.action.Grothendieck} (m : x ⟶ y)
    (hx : x.base = G.singleObjSection.toFunctor.obj (op U))
    (hy : y.base = G.singleObjSection.toFunctor.obj (op U))
    (hm : m.base = eqToHom (hx.trans hy.symm)) : IsIso m := by
  obtain ⟨B,rfl⟩ := A
  obtain ⟨b,x⟩ := x
  obtain ⟨c,y⟩ := y
  dsimp only at hx hy
  subst b
  subst c
  obtain ⟨a,m⟩ := m
  dsimp only at hm
  subst a
  let q := G.singleObjSection.toFunctor.obj (op U)
  let η := Cat.Hom.toNatIso (B.mapId ⟨q⟩)
  let f := η.inv.app x ≫ m
  let A : CoherentGroupPresheafAction G (G.singleObjSection.toFunctor.toPseudofunctor.comp B) := ⟨B,rfl⟩
  let j := actionFiberInclusion A U
  let : IsGroupoid (B.obj ⟨q⟩) := hF
  have eq : j.map f = (⟨𝟙 q,m⟩ : (⟨q,x⟩ : B.Grothendieck) ⟶ ⟨q,y⟩) := by
    refine Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ?_
    change eqToHom _ ≫ (η.hom.app x ≫ η.inv.app x ≫ m) = m
    simp
  exact eq ▸ (j.mapIso (asIso f)).isIso_hom

end HodgeAtoms
