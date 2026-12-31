module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.canonical_sheaf_invertible_over_field
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.integral_curve_effective_cartier_over_field
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry (LineBundleClass)

universe u

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number

/-- An integral curve on a smooth projective surface over a field is a `(-1)`-curve when
both `C · C` and `K_V · C` are `-1`. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.minus_one_curve"]
noncomputable def IsMinusOneCurve
    (k : Type u) [Field k]
    (V : Scheme.{u}) (fV : V ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsIntegral V] [IsProjective fV] [SmoothOfRelativeDimension 2 fV]
    (C : Scheme.{u}) [AlgebraicGeometry.IsIntegral C]
    (fC : C ⟶ Spec (CommRingCat.of k))
    (i : C ⟶ V) [IsClosedImmersion i]
    (_hOver : i ≫ fV = fC)
    (hC : topologicalKrullDim C = 1) : Prop :=
  letI : C.Over (Spec (CommRingCat.of k)) := ⟨fC⟩
  let Y : Over (Spec (CommRingCat.of k)) := Over.mk fV
  haveI : SmoothOfRelativeDimension 2 Y.hom := by
    simpa [Y, Over.mk] using (inferInstance : SmoothOfRelativeDimension 2 fV)
  let hCart : i.ker.IsEffectiveCartierIdeal :=
    HodgeAtoms.integralCurve_isEffectiveCartier V fV C i hC
  LineBundleClass.intersectionNumber k i
      (LineBundleClass.mk
        (HodgeAtoms.«ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»
          i.ker hCart)) = -1 ∧
    LineBundleClass.intersectionNumber k i
      (LineBundleClass.mk ⟨HodgeAtoms.canonicalSheaf Y 2,
        HodgeAtoms.canonicalSheaf_isInvertible Y⟩) = -1

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number
