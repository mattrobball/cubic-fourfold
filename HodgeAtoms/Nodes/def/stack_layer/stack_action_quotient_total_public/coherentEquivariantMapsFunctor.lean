module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_is_fppf_g_torsor
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.coherentEquivariantMapsPrecomp
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.eq_of_comp_fiberInclusion

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite AlgebraicGeometry
open CartesianMonoidalCategory MonoidalCategory
open scoped Bicategory MonObj

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} (G : Grp (Over S))








/-- Equivariant map categories and pullback of maps, as a contravariant functor
of the source scheme with action. -/
def coherentEquivariantMapsFunctor {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F) :
    (Mod (Over S) G.X)ᵒᵖ ⥤ Cat.{u + 1, u + 1} where
  obj Q := Cat.of (CoherentEquivariantMaps G A Q.unop)
  map a := (coherentEquivariantMapsPrecomp G A a.unop).toCatHom
  map_id Q := by
    have pointsIdentity : schemeActionPointsMap G (𝟙 Q.unop) = 𝟙 _ := by
      apply NatTrans.ext
      funext U
      apply ConcreteCategory.hom_ext
      intro x
      change x ≫ 𝟙 Q.unop.X = x
      exact Category.comp_id x
    have labelsIdentity : schemeActionLabelsMap G (𝟙 Q.unop) = 𝟭 _ := by
      simp only [schemeActionLabelsMap, pointsIdentity, Functor.whiskerRight_id',
        Grothendieck.map_id_eq]
    apply Cat.Hom.ext
    apply eq_of_comp_fiberInclusion
    change Functor.Fiber.fiberInclusion ⋙
      (Functor.whiskeringLeft _ _ A.action.Grothendieck).obj
        (schemeActionLabelsMap G (𝟙 Q.unop)) = Functor.Fiber.fiberInclusion
    rw [labelsIdentity, Functor.whiskeringLeft_obj_id, Functor.comp_id]
  map_comp {Q R T} a b := by
    have pointsComp : schemeActionPointsMap G (b.unop ≫ a.unop) =
        schemeActionPointsMap G b.unop ≫ schemeActionPointsMap G a.unop := by
      apply NatTrans.ext
      funext U
      apply ConcreteCategory.hom_ext
      intro x
      change x ≫ (b.unop.hom ≫ a.unop.hom) = (x ≫ b.unop.hom) ≫ a.unop.hom
      exact (Category.assoc _ _ _).symm
    have labelsComp : schemeActionLabelsMap G (b.unop ≫ a.unop) =
        schemeActionLabelsMap G b.unop ⋙ schemeActionLabelsMap G a.unop := by
      simp only [schemeActionLabelsMap, pointsComp, Functor.whiskerRight_comp,
        Grothendieck.map_comp_eq]
    apply Cat.Hom.ext
    apply eq_of_comp_fiberInclusion
    change Functor.Fiber.fiberInclusion ⋙
      (Functor.whiskeringLeft _ _ A.action.Grothendieck).obj
        (schemeActionLabelsMap G (b.unop ≫ a.unop)) =
      Functor.Fiber.fiberInclusion ⋙
        (Functor.whiskeringLeft _ _ A.action.Grothendieck).obj (schemeActionLabelsMap G a.unop) ⋙
        (Functor.whiskeringLeft _ _ A.action.Grothendieck).obj (schemeActionLabelsMap G b.unop)
    rw [labelsComp, Functor.whiskeringLeft_obj_comp]

section Torsors







end Torsors

end HodgeAtoms.Stack
