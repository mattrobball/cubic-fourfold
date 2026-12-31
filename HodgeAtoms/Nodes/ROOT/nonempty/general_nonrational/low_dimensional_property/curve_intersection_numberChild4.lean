module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild3
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_numberChild1
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry (LineBundleClass)

namespace HodgeAtoms
namespace Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number

/-- The canonical class of a smooth projective complex surface is nef precisely
when its intersection with every integral closed curve is nonnegative. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.child4"]
noncomputable def canonicalClassNef
    (V : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension 2 V.structureMap] : Prop := by
  classical
  exact ∀ (C : Scheme) [IsIntegral C] (f : C ⟶ Spec ↧ℂ)
    (i : C ⟶ V.scheme) [IsClosedImmersion i]
    (_hOver : i ≫ V.structureMap = f)
    (_hC : topologicalKrullDim C = 1),
    letI : C.Over (Spec ↧ℂ) := ⟨f⟩
    let omega : TauCeti.AlgebraicGeometry.InvertibleSheaf V.scheme :=
      ⟨HodgeAtoms.canonicalSheaf V.over 2,
        HodgeAtoms.canonicalSurfaceDifferentials_determinant_invertible V⟩
    0 ≤ LineBundleClass.intersectionNumber ℂ i (LineBundleClass.mk omega)

end Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number
end HodgeAtoms
