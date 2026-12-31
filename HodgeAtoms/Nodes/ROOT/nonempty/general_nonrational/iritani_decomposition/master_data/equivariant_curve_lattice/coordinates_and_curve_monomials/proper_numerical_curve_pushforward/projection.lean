module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.proper_numerical_curve_pushforward.projection.curve_image_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.proper_numerical_curve_pushforward.projection.curve_image_point
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.proper_numerical_curve_pushforward.projection

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing

/-- The projection formula for the proper pushforward on one-cycles: pairing of the pushforward with any target line bundle equals pairing of the pullback with the original cycle. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.proper_numerical_curve_pushforward.projection"]
theorem projectionFormula {V W : SmoothProjectiveComplexVariety} (f : V.scheme ⟶ W.scheme) [IsProper f]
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
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f).obj M) z := by
  classical
  letI : DecidableEq V.scheme := Classical.decEq _
  letI : DecidableEq W.scheme := Classical.decEq _
  let push : one_cycle_group.oneCycleGroup V.scheme →+
      one_cycle_group.oneCycleGroup W.scheme :=
    { toFun := fun c => ⟨AlgebraicCycle.map f (fun x : V.scheme => Order.height x)
        (fun y : W.scheme => Order.height y) c.1,
        HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward.properCycleMap_support
          f hbase c⟩
      map_zero' := by
        apply Subtype.ext
        ext y
        simp [AlgebraicCycle.map, Function.locallyFinsupp.map]
      map_add' := by
        intro c d
        apply Subtype.ext
        exact AlgebraicGeometry.AlgebraicCycle.map_add f
          (fun x : V.scheme => Order.height x) (fun y : W.scheme => Order.height y) c.1 d.1 }
  change oneCyclePairing W.structureMap M (push z) =
    oneCyclePairing V.structureMap
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f).obj M) z
  letI : CompactSpace V.scheme := QuasiCompact.compactSpace_of_compactSpace V.structureMap
  letI : CompactSpace W.scheme := QuasiCompact.compactSpace_of_compactSpace W.structureMap
  let coords := one_cycle_group.curveEquivalence V.scheme z
  have hcoords : ∀ g : {x : V.scheme // Order.height x = 1} →₀ ℤ,
      oneCyclePairing W.structureMap M (push ((one_cycle_group.curveEquivalence V.scheme).symm g)) =
      oneCyclePairing V.structureMap
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f).obj M)
        ((one_cycle_group.curveEquivalence V.scheme).symm g) := by
    intro g
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g h ihg ih =>
        simp only [map_add, AddMonoidHom.map_add, push.map_add, ihg, ih]
    | single x n =>
        have hn : Finsupp.single x n = n • (Finsupp.single x 1) := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        have hsingle :
            oneCyclePairing W.structureMap M
                (push ((one_cycle_group.curveEquivalence V.scheme).symm (Finsupp.single x 1))) =
              oneCyclePairing V.structureMap
                ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f).obj M)
                ((one_cycle_group.curveEquivalence V.scheme).symm (Finsupp.single x 1)) := by
          by_cases hdim : Order.height (f.base x.1) = 1
          · simpa [push] using
              HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.proper_numerical_curve_pushforward.projection.projectionCurveImageOne
                f hbase M x hdim
          · have hle : Order.height (f.base x.1) ≤ 1 := by
              simpa only [x.2] using
                (SpecializingMap.height_apply_le_height f.isClosedMap.specializingMap x.1)
            have hzero : Order.height (f.base x.1) = 0 :=
              Order.lt_one_iff.1 (lt_of_le_of_ne hle hdim)
            simpa [push] using
              HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.proper_numerical_curve_pushforward.projection.projectionCurveImagePoint
                f hbase M x hzero
        rw [hn, map_zsmul, push.map_zsmul,
          (oneCyclePairing W.structureMap M).map_zsmul]
        calc
          _ = n • oneCyclePairing V.structureMap
                ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f).obj M)
                ((one_cycle_group.curveEquivalence V.scheme).symm (Finsupp.single x 1)) :=
              congrArg (fun a : ℤ => n • a) hsingle
          _ = _ := ((oneCyclePairing V.structureMap
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f).obj M)).map_zsmul n _).symm
  simpa [coords] using hcoords coords

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.proper_numerical_curve_pushforward.projection
