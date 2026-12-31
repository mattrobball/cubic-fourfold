module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.grading_of_curve_monomials
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring (actualNovikovGrading)

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

/-- The first Chern degree does not change along an equality of proper schemes over the complex
numbers, when the curve classes correspond along it. -/
theorem actualNovikovGrading_transport {A B : Scheme} {fA : A ⟶ S} {fB : B ⟶ S}
    {hA : IsProper fA} {hB : IsProper fB}
    (h : (⟨A, fA, ⟨hA⟩⟩ : Σ (C : Scheme) (f : C ⟶ S), PLift (IsProper f)) = ⟨B, fB, ⟨hB⟩⟩)
    (N M : ℕ) (hNM : N = M)
    {hAd : SmoothOfRelativeDimension N fA} {hBd : SmoothOfRelativeDimension M fB}
    (a : effectiveNumericalCurveClasses fA) (b : effectiveNumericalCurveClasses fB)
    (hab : Eq.ndrec (motive := fun (Y : Σ (C : Scheme) (f : C ⟶ S), PLift (IsProper f)) =>
        oneCycleGroup Y.1 ⧸
          (⨅ L : InvertibleSheaf Y.1, (@oneCyclePairing ℂ _ Y.1 Y.2.1 Y.2.2.down L).ker))
      b.val h.symm = a.val) :
    @actualNovikovGrading ℂ _ (Over.mk fA) hA N hAd a =
      @actualNovikovGrading ℂ _ (Over.mk fB) hB M hBd b := by
  subst hNM
  cases h
  have hab' : b = a := Subtype.ext hab
  rw [hab']

end HodgeAtoms
