module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.normal_cone_section_value
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Group
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.normal_cone_section_value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.section_value_at_cone_point.api

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The value at a chart point agrees with the normal cone value when the
embedding induces the canonical functional at that point. -/
theorem normalConeSectionValue_of_chart_embedding {U P : Scheme.{0}} (i : U ⟶ P)
    [AlgebraicGeometry.IsClosedImmersion i] (T : Over U) (ν : T ⟶ Over.mk i.normalConeToBase)
    (j : Over.mk i.normalConeToBase ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op i.conormal)).X)
    (hj : let ν' : T ⟶ (MorphismProperty.Over.forget _ _ U).obj i.normalConeOver := ν
          relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal T (ν ≫ j) =
            ((Scheme.Modules.pullbackPushforwardAdjunction T.hom).homEquiv
              i.conormal.obj (𝟙_ T.left.Modules)).symm
                (relativeSpecSymmetricAlgebraHomAddEquiv i.conormal T
                  (ν' ≫ (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver)))
    (w : Γ(i.conormal.obj, ⊤)) :
    conePointSectionValue i.conormal T (ν ≫ j) w = normalConeSectionValue i T ν w := by
  rw [normalConeSectionValue_def]
  refine congrArg (fun z => conePointSectionValue i.conormal T z w) ?_
  apply (relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal T).injective
  refine hj.trans ?_
  rw [relativeSpecSymmetricAlgebraPullbackHomEquiv_apply, relativeSpecSymmetricAlgebraHomAddEquiv_apply]

end HodgeAtoms.Stack
