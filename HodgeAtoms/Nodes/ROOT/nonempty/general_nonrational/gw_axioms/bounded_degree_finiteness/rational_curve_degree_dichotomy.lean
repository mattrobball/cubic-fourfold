module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_pairing_nonnegative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_zero_pairing_zero_cycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_zero_cycle_zero_homology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class
public import HodgeAtoms.Nodes.def.geometry.ample_invertible_sheaf
public import Mathlib.Topology.GDelta.MetrizableSpace
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle_public.imageCycle
public import Mathlib.Algebra.Category.Grp.Zero

@[expose] public section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle

namespace HodgeAtoms

/-- A complex map from the projective line to a smooth projective variety has nonnegative degree
against an ample invertible sheaf, and when that degree is zero its homology class vanishes. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_degree_dichotomy"]
theorem rationalCurveDegreeDichotomy
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme) (hA : IsAmple Y.scheme A) :
    let S := Spec (.of ℂ)
    let p := ProjectiveSpace.toBase (Fin 2) S
    letI : IsLocallyNoetherian S := inferInstanceAs (IsLocallyNoetherian (Spec (.of ℂ)))
    letI : CompactSpace S := inferInstanceAs (CompactSpace (PrimeSpectrum ℂ))
    letI : IsNoetherian (Over.mk p).left :=
      { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian p
        toCompactSpace := QuasiCompact.compactSpace_of_compactSpace p }
    ∀ g : Over.mk p ⟶ Y.over,
      0 ≤ cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing Y.structureMap A
          (imageCycle g.left) ∧
        (cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing Y.structureMap A
            (imageCycle g.left) = 0 →
          stableMapHomologyClass Y.over Unit (fun _ => Point.continuousMap g) = 0) := by
  have h1 := rationalCurvePairingNonnegative Y A hA
  have h2 := rationalCurveZeroPairingZeroCycle Y A hA
  have h3 := rationalCurveZeroCycleZeroHomology Y A hA
  dsimp only at h1 h2 h3
  refine fun g => ⟨h1 g, fun h => h3 g (h2 g h)⟩

end HodgeAtoms
