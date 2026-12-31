module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_pullback_degree_nonnegative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_pairing_eq_pullback_euler_degree
public import HodgeAtoms.Nodes.def.geometry.ample_invertible_sheaf
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.RingTheory.Nagata
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle_public.imageCycle

@[expose] public section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle

namespace HodgeAtoms

/-- Step of the rational-curve degree dichotomy: the degree against an ample sheaf is nonnegative. -/
@[blueprint "rational_curve_pairing_nonnegative"]
theorem rationalCurvePairingNonnegative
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
          (imageCycle g.left) := by
  dsimp
  let S := Spec (.of ℂ)
  let p := ProjectiveSpace.toBase (Fin 2) S
  letI : IsLocallyNoetherian S := inferInstanceAs (IsLocallyNoetherian (Spec (.of ℂ)))
  letI : CompactSpace S := inferInstanceAs (CompactSpace (PrimeSpectrum ℂ))
  letI : IsNoetherian (Over.mk p).left :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian p
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace p }
  intro g
  rw [HodgeAtoms.rationalCurvePairingEqPullbackEulerDegree Y A g]
  exact HodgeAtoms.rationalCurvePullbackDegreeNonnegative Y A hA g

end HodgeAtoms
