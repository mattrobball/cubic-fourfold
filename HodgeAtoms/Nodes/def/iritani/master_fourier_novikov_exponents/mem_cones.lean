module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.exponent_cone

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

/-- The Novikov exponents of the effective curve classes of the source, of the blowup and of the
center lie in the source chamber cone, in the blowup chamber cone and in the effective cone. -/
@[blueprint "master_fourier_novikov_exponents_mem_cones"]
theorem masterFourierNovikovExponents_mem_cones
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let ex := masterFourierNovikovExponents X I r hr codimension g
    (∀ d, ex.1 d ∈ lat.2.1.2.1) ∧ (∀ d, ex.2.1 d ∈ lat.2.1.2.2) ∧ ∀ d, (ex.2.2 d).1 ∈ lat.2.1.1 :=
  ⟨fourierInputExponentX_mem X I r hr codimension g,
    fourierInputExponentT_mem X I r hr codimension g,
    fourierInputExponentZ_fst_mem X I r hr codimension g⟩

end HodgeAtoms
