module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.proper_cycle_pairing_projection_formula
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.proper_numerical_curve_pushforward.projection

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing

/-- Projection formula for a single curve generator whose image remains one-dimensional. -/
@[blueprint "projection_curve_image_one"]
theorem projectionCurveImageOne {V W : SmoothProjectiveComplexVariety}
    (f : V.scheme ⟶ W.scheme) [IsProper f]
    (hbase : f ≫ W.structureMap = V.structureMap)
    (M : TauCeti.AlgebraicGeometry.InvertibleSheaf W.scheme)
    (x : {x : V.scheme // Order.height x = 1})
    (himage : Order.height (f.base x.1) = 1) :
    letI : DecidableEq V.scheme := Classical.decEq _
    letI : DecidableEq W.scheme := Classical.decEq _
    oneCyclePairing W.structureMap M
        ⟨AlgebraicCycle.map f (fun x : V.scheme => Order.height x)
          (fun y : W.scheme => Order.height y)
          ((one_cycle_group.curveEquivalence V.scheme).symm (Finsupp.single x 1)).1,
          HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward.properCycleMap_support
            f hbase ((one_cycle_group.curveEquivalence V.scheme).symm (Finsupp.single x 1))⟩ =
      oneCyclePairing V.structureMap
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f).obj M)
        ((one_cycle_group.curveEquivalence V.scheme).symm (Finsupp.single x 1)) := by
  exact HodgeAtoms.BlowupCoefficientRings.properCyclePairing_projection_formula
    (K := ℂ) (V := V.scheme) (W := W.scheme)
    (v := V.structureMap) (w := W.structureMap)
    f hbase M ((one_cycle_group.curveEquivalence V.scheme).symm (Finsupp.single x 1))

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.proper_numerical_curve_pushforward.projection
