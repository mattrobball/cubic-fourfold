module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

/-- Naturality of the bridging isomorphism between the internal-hom-into-the-unit
functors attached to two monoidal closed structures on one monoidal category. -/
theorem monoidalClosedIhomFlipUnitIsoChange_natural {C : Type*} [Category C]
    [MonoidalCategory C] (c₁ c₂ : MonoidalClosed C) {X X' : Cᵒᵖ} (h : X' ⟶ X) :
    ((@MonoidalClosed.internalHom C _ _ c₁).flip.obj (𝟙_ C)).map h ≫
        (monoidalClosedIhomFlipUnitIsoChange c₁ c₂).hom.app X =
      (monoidalClosedIhomFlipUnitIsoChange c₁ c₂).hom.app X' ≫
        ((@MonoidalClosed.internalHom C _ _ c₂).flip.obj (𝟙_ C)).map h :=
  (monoidalClosedIhomFlipUnitIsoChange c₁ c₂).hom.naturality h

end HodgeAtoms.Stack
