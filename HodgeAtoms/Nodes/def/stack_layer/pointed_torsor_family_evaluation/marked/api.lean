module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.pointed_torsor_family_evaluation
import all HodgeAtoms.Nodes.«def».stack_layer.pointed_torsor_family_evaluation

/-! # The evaluation at marked points, on arrows -/

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

universe u v₁ u₁

namespace HodgeAtoms.Stack.PointedTorsorFamily

variable {S : Scheme.{u}} {G : Grp (Over S)} {D₀ : Type u₁} [Category.{v₁} D₀]
  {β : D₀ ⥤ Pseudofunctor.CoGrothendieck (quotientSlice G.X (Over.mk (𝟙 S)))}
  (s : PointedTorsorFamily β) {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
  (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))

/-- Evaluation of a modification is its component at the marked point. -/
@[blueprint "pointed_torsor_family_evaluation_map"]
theorem evaluation_map_eq (d : D₀)
    {x y : CoherentEquivariantMaps G A ((torsorTotalSpace G).obj (β.obj d))} (ξ : x ⟶ y) :
    ((s.evaluation A hF).ev d).map ξ =
      eqToHom (s.evaluation_ev_obj A hF d x) ≫
        (Functor.Fiber.fiberInclusion.map ξ).app (unitLabel (s.sec d)) ≫
        eqToHom (s.evaluation_ev_obj A hF d y).symm := by
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The evaluation of a restricted equivariant map is the value of the map at the image of the
marked point. -/
theorem evaluation_obj_restrict {a b : D₀} (f : a ⟶ b)
    (x : CoherentEquivariantMaps G A ((torsorTotalSpace G).obj (β.obj b))) :
    (Functor.Fiber.fiberInclusion.obj x).obj
        ((schemeActionLabelsMap G ((torsorTotalSpace G).map (β.map f))).obj
          (unitLabel (s.sec a))) =
      ((s.evaluation A hF).ev a).obj
        ((((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G A).map
          (β.map f).op).toFunctor.obj x) := by
  rfl

/-- The comparison of evaluations is the value on any labelled arrow from the marked point of the
target torsor to the image of the marked point of the source torsor. -/
theorem evaluation_θ_eq {a b : D₀} (f : a ⟶ b)
    (x : CoherentEquivariantMaps G A ((torsorTotalSpace G).obj (β.obj b)))
    (m : unitLabel (s.sec b) ⟶
      (schemeActionLabelsMap G ((torsorTotalSpace G).map (β.map f))).obj (unitLabel (s.sec a))) :
    (s.evaluation A hF).θ f x =
      eqToHom (s.evaluation_ev_obj A hF b x) ≫ (Functor.Fiber.fiberInclusion.obj x).map m ≫
        eqToHom (s.evaluation_obj_restrict hF f x) := by
  have hm : (s.ptInitial b).to
      ((schemeActionLabelsMap G ((torsorTotalSpace G).map (β.map f))).obj (s.pt a)) = m :=
    (s.ptInitial b).hom_ext _ _
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact congrArg x.val.map hm

end HodgeAtoms.Stack.PointedTorsorFamily
