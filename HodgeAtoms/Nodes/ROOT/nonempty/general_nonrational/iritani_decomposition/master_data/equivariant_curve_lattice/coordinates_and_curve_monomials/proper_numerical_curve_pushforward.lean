module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.proper_numerical_curve_pushforward.projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.proper_numerical_curve_pushforward.local
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.proper_numerical_curve_pushforward

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing

/-- The proper pushforward on one-cycles is the dimension-weighted native
`AlgebraicCycle.map`. Its pairing with every target invertible sheaf is the
pairing of the pulled-back sheaf with the original cycle, including cycles
whose components are contracted by `f`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.proper_numerical_curve_pushforward"]
theorem properCurvePushforwardProjectionFormula
    {V W : SmoothProjectiveComplexVariety} (f : V.scheme ⟶ W.scheme) [IsProper f]
    (hbase : f ≫ W.structureMap = V.structureMap)
    (M : TauCeti.AlgebraicGeometry.InvertibleSheaf W.scheme)
    (z : one_cycle_group.oneCycleGroup V.scheme) :
    letI : DecidableEq V.scheme := Classical.decEq _
    letI : DecidableEq W.scheme := Classical.decEq _
    oneCyclePairing W.structureMap M
        ⟨AlgebraicCycle.map f (fun x : V.scheme => Order.height x)
          (fun y : W.scheme => Order.height y) z.1,
          HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward.properCycleMap_support
            f hbase z⟩ =
      oneCyclePairing V.structureMap
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f).obj M) z ∧
      HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward.properNumericalCurvePushforward
          f hbase
          (QuotientAddGroup.mk'
            (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf V.scheme,
              (oneCyclePairing V.structureMap L).ker) z) =
        QuotientAddGroup.mk'
          (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf W.scheme,
            (oneCyclePairing W.structureMap L).ker)
          ⟨AlgebraicCycle.map f (fun x : V.scheme => Order.height x)
          (fun y : W.scheme => Order.height y) z.1,
          HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward.properCycleMap_support
            f hbase z⟩ ∧
      (∀ x : V.scheme, Order.height x = 1 →
        (Order.height (f x) ≠ 1 →
          AlgebraicCycle.map f (fun x : V.scheme => Order.height x)
            (fun y : W.scheme => Order.height y)
            (Function.locallyFinsuppWithin.single x (1 : ℤ)) = 0) ∧
        (Order.height (f x) = 1 →
          AlgebraicCycle.map f (fun x : V.scheme => Order.height x)
            (fun y : W.scheme => Order.height y)
            (Function.locallyFinsuppWithin.single x (1 : ℤ)) =
          Function.locallyFinsuppWithin.single (f x) (f.residueDegree x : ℤ))) := by
  classical
  exact ⟨HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.proper_numerical_curve_pushforward.projection.projectionFormula
      f hbase M z,
    by rfl,
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.proper_numerical_curve_pushforward.local.localPushforward
      f⟩

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.proper_numerical_curve_pushforward
