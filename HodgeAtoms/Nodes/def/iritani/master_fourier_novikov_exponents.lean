module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.abstract_lattice_and_formal_monomials
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import Hironaka.AnalyticSpace.KSpace
public import Mathlib.Algebra.Divisibility.Prod
public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Module.Torsion.Prod
public import Mathlib.Algebra.Order.Ring.Prod
public import Mathlib.Algebra.Order.Star.Prod
public import Mathlib.Algebra.Order.SuccPred.TypeTags
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Bicategory.Product
public import Mathlib.CategoryTheory.DifferentialObject
public import Mathlib.CategoryTheory.Discrete.SumsProducts
public import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Normal
public import Mathlib.CategoryTheory.Monoidal.Ring
public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Data.Nat.Upto
public import Mathlib.Data.Sigma.Interval
public import Mathlib.GroupTheory.ArchimedeanDensely
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.GroupAction.CardCommute
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Order.Category.OmegaCompletePartialOrder
public import Mathlib.Topology.Separation.CompletelyRegular
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
public import TauCeti.Topology.Separation.Sigma

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I


/-- The ordinary Novikov exponents in the two divisor chambers and at the
center. The center uses the power of w = q^(-1/(r-1)), before adjoining the
extra square root needed for the scalar amplitude when r is odd. -/
@[blueprint "master_fourier_novikov_exponents"]
def masterFourierNovikovExponents (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :=
  let Xt := smoothCenterBlowupVariety X I r hr codimension
  let data := masterCenterNormalData X I r hr codimension
  let Z := data.1
  let N := data.2.2.2.2.2.2.1
  let incl : Z.scheme ⟶ X.scheme := data.2.1.hom.left ≫ I.subschemeι
  letI : IsClosedImmersion incl := by dsimp only [incl]; infer_instance
  have commutes : incl ≫ X.structureMap = Z.structureMap := by
    rw [Category.assoc]
    exact Over.w data.2.1.hom
  letI : IsProper I.blowUpπ := by
    letI := LocallyOfFiniteType.isLocallyNoetherian X.over.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  letI : IsProper (Bl[X.over,I]).hom := inferInstanceAs (IsProper (I.blowUpπ ≫ X.over.hom))
  let push : _ →+ _ := properNumericalCurvePushforward I.blowUpπ
    (rfl : I.blowUpπ ≫ X.over.hom = (Bl[X.over,I]).hom)
  let exceptional := degreeOnNumericalQuotient (Bl[X.over,I]).hom g.ordinaryCartier.toInvertibleSheaf.dual
  let rho := degreeOnNumericalQuotient Z.over.hom ((FiniteLocallyFreeSheaf.determinant Z.scheme r).obj N)
  (fun d : effectiveNumericalCurveClasses X.structureMap => (d.val, (0 : Fin 3 → ℤ)),
   fun d : effectiveNumericalCurveClasses Xt.structureMap =>
     (push d.val, ![0, -exceptional d.val, exceptional d.val]),
   fun d : effectiveNumericalCurveClasses Z.structureMap =>
     (((numericalInclusionPushforward incl commutes d).val, (0 : Fin 3 → ℤ)), rho d.val))

end HodgeAtoms
