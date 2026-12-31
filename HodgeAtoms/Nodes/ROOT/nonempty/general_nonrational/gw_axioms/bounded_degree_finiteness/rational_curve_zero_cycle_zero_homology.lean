module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_zero_cycle_constant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_is_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class_contracted_component
public import HodgeAtoms.Nodes.def.geometry.ample_invertible_sheaf
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.RingTheory.Nagata
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle_public.imageCycle

@[expose] public section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle

namespace HodgeAtoms

/-- Step of the rational-curve degree dichotomy: a vanishing image cycle forces the pushed-forward
homology class to vanish. -/
@[blueprint "rational_curve_zero_cycle_zero_homology"]
theorem rationalCurveZeroCycleZeroHomology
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
      imageCycle g.left = 0 →
        stableMapHomologyClass Y.over Unit (fun _ => Point.continuousMap g) = 0 := by
  intro S p g hg
  letI : IsNoetherian (Over.mk p).left :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian p
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace p }
  obtain ⟨y, hconst⟩ := rationalCurveZeroCycleConstant Y _ projectiveLine_isCurveOver g hg
  rw [hconst]
  exact stableMapHomologyClass_contracted_component Y.over y

end HodgeAtoms
