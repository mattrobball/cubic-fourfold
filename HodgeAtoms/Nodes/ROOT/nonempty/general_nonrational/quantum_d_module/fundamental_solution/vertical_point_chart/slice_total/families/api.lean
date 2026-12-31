module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.slice_total
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.slice_total

/-! # The total functor over a slice in explicit form -/

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{0}}

/-- The total functor of a transformation over a slice, in explicit form. -/
abbrev sliceTotalExplicit {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}} {X : SchPseudofunctor.{0}}
    (j : F ⟶ (Over.forget S).op.toPseudofunctor.comp X) :
    (F.comp catULift.{1}).CoGrothendieck ⥤ X.CoGrothendieck where
  obj x := ⟨x.base.left, (j.app ⟨op x.base⟩).toFunctor.obj x.fiber⟩
  map {x y} f := Pseudofunctor.CoGrothendieck.Hom.mk f.base.left
    ((j.app ⟨op x.base⟩).toFunctor.map f.fiber.down ≫
      (j.naturality f.base.op.toLoc).hom.toNatTrans.app y.fiber)
  map_id x := by exact (sliceTotalDown j).map_id x
  map_comp f g := by exact (sliceTotalDown j).map_comp f g

/-- A property of the explicit total functor holds for the total functor. -/
theorem sliceTotalDown_cases {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {X : SchPseudofunctor.{0}} (j : F ⟶ (Over.forget S).op.toPseudofunctor.comp X)
    (P : ∀ G : (F.comp catULift.{1}).CoGrothendieck ⥤ X.CoGrothendieck,
      (∀ x, (G.obj x).base ⟶ x.base.left) → Prop)
    (h : P (sliceTotalExplicit j) (fun x => 𝟙 x.base.left)) :
    P (sliceTotalDown j) (fun x => (sliceTotalDownBase j).hom.app x) := by
  exact h

end HodgeAtoms.Stack
