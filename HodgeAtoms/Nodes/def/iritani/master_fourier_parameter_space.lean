module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.fourier_chart_factors
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.DifferentialObject
public import Mathlib.CategoryTheory.LocallyCartesianClosed.ChosenPullbacksAlong
public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.Data.DFinsupp.Multiset
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Data.Nat.Upto
public import Mathlib.Order.Sigma
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.Topology.Instances.ZMod

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I


/-- Factor pairs in the two geometric chambers, followed by the branchwise
translated and amplitude-normalized center pairs, in the variable w. -/
@[blueprint "master_fourier_parameter_space"]
structure MasterFourierParameterSpace (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {J : Type} (bulkDegree : J → ℤ) : Type where
  source :
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    FourierChartFactors (ComplexPoint X.over) _ J lat.2.1.2.1 lat.1.2.2.2 bulkDegree
  blowup :
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    FourierChartFactors (ComplexPoint Xt.over) _ J lat.2.1.2.2 lat.1.2.2.2 bulkDegree
  center :
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let Z := (masterCenterNormalData X I r hr codimension).1
    Fin (r - 1) → FourierChartFactors (ComplexPoint Z.over) _ J
      ((lat.2.1.1 : Set _) ×ˢ (Set.univ : Set ℤ))
      (fun d => lat.1.2.2.2 d.1 - 2 * d.2) bulkDegree

end HodgeAtoms
