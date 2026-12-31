module

public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.EquivariantDmStackMorphism
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.target_action
import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_map_projections
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false in
/-- To linearize a map into a scheme it suffices to compute the target value
after translation on each test point, using any common base map for the points. -/
theorem schemeTargetEquivariant {S : Scheme.{u}} (T : Grp (Over S)) (Y : Over S)
    [ModObj T.X Y] (X : StackOver S) (a : DmStackGroupAction (G := T.X) X.X X.toBase)
    (F : StackInGroupoids.Hom X.X (schemeStack Y.left))
    (ho : F.vcomp (schemeStackMap Y.hom) = X.toBase)
    (he : ∀ (V : Scheme.{u}) (z : (groupSchemeActionProduct T.X X).X.toSchPseudofunctor.obj ⟨op V⟩),
      ∃ (k : V ⟶ S) (g : Over.mk k ⟶ T.X) (y : Over.mk k ⟶ Y),
        z.fst.down.as = g.left ∧ ((F.app ⟨op V⟩).toFunctor.obj z.snd).down.as = y.left ∧
        (((a.smul.vcomp F).app ⟨op V⟩).toFunctor.obj z).down.as = (g • y).left) :
    ∃ b : DmStackGroupAction (G := T.X) (schemeStack Y.left) (schemeStackMap Y.hom),
      Nonempty (EquivariantDmStackMorphism X.X (schemeStack Y.left) X.toBase
        (schemeStackMap Y.hom) F a b) := by
  obtain ⟨b, hb⟩ := schemeTargetAction T Y
  let M : StackOver S := ⟨schemeStack Y.left, schemeStackMap Y.hom⟩
  let f : StackOver.Hom X M := Over.homMk F ho
  let p := (groupSchemeActionProductMap T.X f).left
  obtain ⟨h₁, h₂⟩ := groupSchemeActionProductMap_projections T.X f
  refine ⟨b, ⟨⟨ho, p, h₁, h₂, ?_⟩⟩⟩
  apply strongTrans_eq_of_pt (P := yoneda.obj Y.left)
  intro V z
  obtain ⟨k, g, y, hg, hy, ht⟩ := he V z
  have e₁ := congrArg (fun j : StackInGroupoids.Hom (groupSchemeActionProduct T.X X).X
      (schemeStack T.X.left) => ((j.app ⟨op V⟩).toFunctor.obj z).down.as) h₁
  have e₂ := congrArg (fun j : StackInGroupoids.Hom (groupSchemeActionProduct T.X X).X
      (schemeStack Y.left) => ((j.app ⟨op V⟩).toFunctor.obj z).down.as) h₂
  exact ht.trans (hb V ((p.app ⟨op V⟩).toFunctor.obj z) g y (e₁.trans hg) (e₂.trans hy)).symm

end HodgeAtoms
