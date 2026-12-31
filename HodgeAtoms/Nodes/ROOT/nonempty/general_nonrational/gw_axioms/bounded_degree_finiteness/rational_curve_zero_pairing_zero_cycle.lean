module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_constant_map_zero_cycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_nonconstant_positive_pairing
public import HodgeAtoms.Nodes.def.geometry.ample_invertible_sheaf
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.RingTheory.Nagata
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_is_curve
import TauCeti.AlgebraicGeometry.Scheme.ConstantOnClosed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle_public.imageCycle

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle

namespace HodgeAtoms

/-- Step of the rational-curve degree dichotomy: zero degree against an ample sheaf forces the
image cycle to vanish. -/
@[blueprint "rational_curve_zero_pairing_zero_cycle"]
theorem rationalCurveZeroPairingZeroCycle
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
      cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing Y.structureMap A
          (imageCycle g.left) = 0 → imageCycle g.left = 0 := by
  classical
  dsimp only
  intro g hdeg
  by_contra hne
  have hconst : ∃ y : Y.scheme,
      ∀ x : (Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)))).left, g.left x = y := by
    by_contra hnonconst
    letI : IsLocallyNoetherian (Spec (.of ℂ)) :=
      inferInstanceAs (IsLocallyNoetherian (Spec (.of ℂ)))
    letI : CompactSpace (Spec (.of ℂ)) := inferInstanceAs (CompactSpace (PrimeSpectrum ℂ))
    letI : IsNoetherian (Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)))).left :=
      { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian
          (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)))
        toCompactSpace := QuasiCompact.compactSpace_of_compactSpace
          (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ))) }
    have hpos := rationalCurveNonconstantPositivePairing Y A hA _ projectiveLine_isCurveOver g hnonconst
    omega
  have hheight : ∀ x : (Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)))).left,
      closure {x} ∈ irreducibleComponents (Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)))).left →
      Order.height x = 1 → Order.height (g.left x) = 0 := by
    obtain ⟨y, hall⟩ := hconst
    by_cases hne' : Nonempty (Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)))).left
    · have hyclosed : IsClosed ({y} : Set Y.scheme) := by
        have hsub : (g.left '' (Set.univ : Set (Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)))).left)).Subsingleton := by
          intro a ha b hb
          obtain ⟨x, _, rfl⟩ := ha
          obtain ⟨x', _, rfl⟩ := hb
          rw [hall x, hall x']
        have hloc : IsLocallyClosed (Set.univ : Set (Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)))).left) :=
          ⟨Set.univ, Set.univ, isOpen_univ, isClosed_univ, by simp⟩
        have hnonempty : (Set.univ : Set (Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)))).left).Nonempty := by
          obtain ⟨x0⟩ := hne'
          exact ⟨x0, Set.mem_univ x0⟩
        haveI : JacobsonSpace Y.over.left := LocallyOfFiniteType.jacobsonSpace Y.over.hom
        haveI : LocallyOfFiniteType (g.left ≫ Y.over.hom) := by
          rw [Over.w g]
          show LocallyOfFiniteType (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)))
          infer_instance
        haveI : LocallyOfFiniteType g.left :=
          locallyOfFiniteType_of_comp g.left Y.over.hom
        obtain ⟨y', hy'closed, himage⟩ :=
          AlgebraicGeometry.Scheme.Hom.exists_isClosed_singleton_image_eq g.left hloc hnonempty hsub
        obtain ⟨x0⟩ := hne'
        have hmem : y ∈ g.left '' (Set.univ : Set (Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)))).left) :=
          ⟨x0, Set.mem_univ x0, hall x0⟩
        rw [himage] at hmem
        have hyy' : y = y' := by simpa using hmem
        rw [hyy']
        exact hy'closed
      have hy0 : Order.height y = 0 := AlgebraicGeometry.Scheme.height_of_isClosed hyclosed
      intro x _ _
      rw [hall x]
      exact hy0
    · intro x _ _
      exact (hne' ⟨x⟩).elim
  letI : IsLocallyNoetherian (Spec (.of ℂ)) :=
    inferInstanceAs (IsLocallyNoetherian (Spec (.of ℂ)))
  letI : CompactSpace (Spec (.of ℂ)) := inferInstanceAs (CompactSpace (PrimeSpectrum ℂ))
  letI : IsNoetherian (Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)))).left :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian
        (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)))
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace
        (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ))) }
  exact hne (rationalCurveConstantMapZeroCycle g.left hheight)

end HodgeAtoms
