module
public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.RingTheory.Nagata
public import TauCeti.AlgebraicGeometry.Noetherian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.proper_cycle_pairing_general_image_cycle_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_is_curve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle_public.imageCycle


@[expose] public section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle

namespace HodgeAtoms

/-- The image-cycle pairing of a rational curve is the Euler degree of the pulled-back sheaf. -/
@[blueprint "rational_curve_pairing_eq_pullback_euler_degree"]
theorem rationalCurvePairingEqPullbackEulerDegree
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (g : Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ))) ⟶ Y.over) :
    let S := Spec (.of ℂ)
    let p := ProjectiveSpace.toBase (Fin 2) S
    letI : IsLocallyNoetherian S := inferInstanceAs (IsLocallyNoetherian (Spec (.of ℂ)))
    letI : CompactSpace S := inferInstanceAs (CompactSpace (PrimeSpectrum ℂ))
    letI : IsNoetherian (Over.mk p).left :=
      TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType p
    cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing Y.structureMap A
      (imageCycle g.left) =
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj A).eulerDegree ℂ := by
  let S' := Spec (.of ℂ)
  let p' := ProjectiveSpace.toBase (Fin 2) S'
  letI : IsLocallyNoetherian S' := inferInstanceAs (IsLocallyNoetherian (Spec (.of ℂ)))
  letI : CompactSpace S' := inferInstanceAs (CompactSpace (PrimeSpectrum ℂ))
  letI : IsNoetherian (Over.mk p').left :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType p'
  letI : (Over.mk p').left.Over S' := ⟨(Over.mk p').hom⟩
  letI : (Over.mk p').left.IsCurveOver ℂ := HodgeAtoms.projectiveLine_isCurveOver
  letI : IsProper (Y.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper Y.structureMap)
  exact HodgeAtoms.BlowupCoefficientRings.properCyclePairing_generalImageCyclePairing
    (k := ℂ) g.left (Over.w g) A

end HodgeAtoms
