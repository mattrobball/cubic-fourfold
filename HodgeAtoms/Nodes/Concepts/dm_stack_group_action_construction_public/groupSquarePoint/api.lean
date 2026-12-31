module

public import HodgeAtoms.Nodes.Concepts.dm_stack_group_action_construction_public.groupSquarePoint
import all HodgeAtoms.Nodes.Concepts.dm_stack_group_action_construction_public.groupSquarePoint

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CartesianMonoidalCategory MonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v w z

attribute [local instance] CategoryTheory.uliftCategory




/-- The group multiplication map multiplies the two points over any common structure map. -/
theorem groupSquareMultiplication_point {S : Scheme.{u}} (G : Over S) [GrpObj G]
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : (gSq (G := G)).toSchPseudofunctor.obj V)
    {a : V.as.unop ⟶ S} (g₁ g₂ : Over.mk a ⟶ G)
    (h₁ : g₁.left = x.fst.down.as) (h₂ : g₂.left = x.snd.down.as) :
    (((groupSquareMultiplication G).app V).toFunctor.obj x).down.as = (g₁ * g₂).left := by
  have ha : a = x.fst.down.as ≫ G.hom :=
    (Over.w g₁).symm.trans (congrArg (· ≫ G.hom) h₁)
  subst a
  change (groupSquarePoint G V x ≫ μ[G]).left =
    (CartesianMonoidalCategory.lift g₁ g₂ ≫ μ[G]).left
  apply congrArg (fun k => (k ≫ μ[G]).left)
  exact congrArg₂ CartesianMonoidalCategory.lift
    (Over.OverMorphism.ext h₁.symm) (Over.OverMorphism.ext h₂.symm)





end HodgeAtoms
