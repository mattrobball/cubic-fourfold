module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.slice_total
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.slice_total

/-! # The functors of total categories over a slice as composites -/

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

/-- Forgetting the universe lift of the arrows in the fibres is an equivalence. -/
theorem coGrothendieckDownULift_isEquivalence {C : Type 1} [Category.{0} C]
    (X : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{0, 1}) : (coGrothendieckDownULift X).IsEquivalence where
  faithful := ⟨by
    intro a b f g h
    obtain ⟨fb, ff⟩ := f
    obtain ⟨gb, gf⟩ := g
    obtain rfl : fb = gb := congrArg Pseudofunctor.CoGrothendieck.Hom.base h
    have h2 := Pseudofunctor.CoGrothendieck.Hom.congr h
    obtain rfl : ff = gf := ULift.down_injective (h2.trans (Category.comp_id _))
    rfl⟩
  full := ⟨fun f => ⟨⟨f.base, ULift.up f.fiber⟩, rfl⟩⟩
  essSurj := ⟨fun x => ⟨⟨x.base, x.fiber⟩, ⟨Iso.refl _⟩⟩⟩

end HodgeAtoms.Stack
