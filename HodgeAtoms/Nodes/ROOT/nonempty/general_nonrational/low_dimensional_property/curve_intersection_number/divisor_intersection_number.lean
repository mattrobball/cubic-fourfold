module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf
public import Other.AlgebraicGeometry.SmoothProjectiveVariety

@[expose] public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry (LineBundleClass)

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number

/-- For an effective Cartier divisor `D`, `D · C` is `O_V(D) · C`, using the
existing dual of its invertible ideal sheaf. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.divisor_intersection_number"]
noncomputable def divisorIntersectionNumber
    (V : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension 2 V.structureMap]
    (C : Scheme) [IsIntegral C]
    (f : C ⟶ Spec ↧ℂ)
    (i : C ⟶ V.scheme) [IsClosedImmersion i]
    (_hOver : i ≫ V.structureMap = f)
    (_hC : topologicalKrullDim C = 1)
    (D : V.scheme.IdealSheafData)
    (hD : D.IsEffectiveCartierIdeal) : ℤ :=
  letI : C.Over (Spec ↧ℂ) := ⟨f⟩
  LineBundleClass.intersectionNumber ℂ i
    (LineBundleClass.mk (HodgeAtoms.«ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf» D hD))


end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number
