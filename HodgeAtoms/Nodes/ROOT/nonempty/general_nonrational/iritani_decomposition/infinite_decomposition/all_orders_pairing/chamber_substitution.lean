module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.chamber_columns
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.chamber_lattice_facts

/-!
The substitution of the exceptional variable sends the blowup chamber of the equivariant curve
lattice to the common curve monoid.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

open HodgeAtoms.BlowupCoefficientRings

namespace HodgeAtoms

local notation "S[ℂ]" => Spec (CommRingCat.of ℂ)
local notation "Pline[ℂ]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S[ℂ])

variable {X : Over S[ℂ]} [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
  [IsProjective X.hom] (I : X.left.IdealSheafData)
  [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (model : Σ T : Grp (Over S[ℂ]), ModObj T.X Pline[ℂ])
  (g : degenerationGeometry X I model)

/-- In the equivariant curve lattice, the substitution of the exceptional variable sends every
element of the blowup chamber to the common curve monoid. -/
theorem blowupSubstitution_mem_of_mem_chamber (s : ℕ) :
    let lat := equivariantCurveLattice ℂ X I r hr hcodim model g
    ∀ l ∈ lat.2.1.2.2, (blowupSubstitutionCoordinates _ s).1 l ∈ lat.2.1.1 :=
  blowupSubstitutionCoordinates_mem s (fourierChamberLatticeFacts_hgQ_zero I r hr hcodim model g)
    (fourierChamberLatticeFacts_hy_mem I r hr hcodim model g)
    (fourierChamberLatticeFacts_Ct_decomp I r hr hcodim model g)

end HodgeAtoms
