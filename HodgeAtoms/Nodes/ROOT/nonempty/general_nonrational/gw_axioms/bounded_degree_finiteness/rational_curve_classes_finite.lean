module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite.binary_form_map_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite.fiber_class_eq_stable_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite.fiber_class_values_finite
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class
public import HodgeAtoms.Nodes.def.geometry.ample_invertible_sheaf
public import Mathlib.Topology.GDelta.MetrizableSpace
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle_public.imageCycle
public import Mathlib.Algebra.Category.Grp.Zero
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle

namespace HodgeAtoms

/-- Complex maps from the projective line to a smooth projective variety, of bounded degree
against an ample invertible sheaf, represent only finitely many integral homology classes. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite"]
theorem rationalCurveClassesFinite
    (Y : SmoothProjectiveComplexVariety) (hP : IsGrothendieckProjective Y.structureMap)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme) (hA : IsAmple Y.scheme A) (E : ℝ) :
    let S := Spec (.of ℂ)
    let p := ProjectiveSpace.toBase (Fin 2) S
    letI : IsLocallyNoetherian S := inferInstanceAs (IsLocallyNoetherian (Spec (.of ℂ)))
    letI : CompactSpace S := inferInstanceAs (CompactSpace (PrimeSpectrum ℂ))
    letI : IsNoetherian (Over.mk p).left :=
      { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian p
        toCompactSpace := QuasiCompact.compactSpace_of_compactSpace p }
    {γ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (TopCat.of (ComplexPoint Y.over)) |
      ∃ g : Over.mk p ⟶ Y.over,
        ((cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing Y.structureMap A
            (imageCycle g.left) : ℤ) : ℝ) ≤ E ∧
          stableMapHomologyClass Y.over Unit (fun _ => Point.continuousMap g) = γ}.Finite := by
  have : IsGrothendieckProjective Y.structureMap := hP
  obtain ⟨T, q, hFT, hQC, F, hFover, hcov⟩ := binaryFormMapFamily Y.structureMap A hA E
  obtain ⟨ξ, hcover⟩ := fiberClassEqStableClass Y T q F hFover
  haveI : LocallyOfFiniteType q := hFT
  haveI : QuasiCompact q := hQC
  have hfin := fiberClassValuesFinite Y T q ξ
  dsimp only
  refine hfin.subset ?_
  rintro γ ⟨g, hdeg, hclass⟩
  have hg_over : g.left ≫ Y.structureMap = ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)) :=
    g.w
  obtain ⟨t, htq, hg⟩ := hcov g.left hg_over hdeg
  let t' : ComplexPoint (Over.mk q) := Over.homMk t htq
  refine ⟨t', ?_⟩
  rw [hcover t' g hg]
  exact hclass

end HodgeAtoms
