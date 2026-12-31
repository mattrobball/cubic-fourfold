module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.connection_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.parameter_laurent_support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.homogeneity_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.degree_two_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.jacobian_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.xy_free_clause
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations

public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_series_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti

public noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry

namespace HodgeAtoms

open BlowupCoefficientRings CurveEnergyAndConeFiltrations
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I
local notation "Zover[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Hℂ[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n

local notation "HT" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClassT" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))
local notation "KIdx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e
local notation "Zsub[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)

/-- A reconstructed solution for the blowup: homogeneous bases of the cohomology of the base and of
the center containing the units, a normalized Fourier frame, the Kirwan basis of the cohomology of
the blowup, and the reconstruction `(coords, comparison, fundamental)` of these data. -/
@[blueprint "kirwan_reconstruction"]
structure KirwanReconstruction
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hKir : DegenerationHyperplaneClasses gKir)
    (ω : AmpleRealDivisorClass DeformationCenter[X.over,I].blowUp) where
  /-- The ample class measuring curve energy. -/
  ample : AmpleRealDivisorClass X.scheme
  /-- The index of the base classes of each degree. -/
  ιX : ℕ → Type
  /-- The index of the center classes of each degree. -/
  ιZ : ℕ → Type
  /-- The basis of the cohomology of the base. -/
  bX : ∀ q, Module.Basis (ιX q) ℂ (HT (TopCat.of (ComplexPoint X.over)) q)
  /-- The basis of the cohomology of the center. -/
  bZ : ∀ q, Module.Basis (ιZ q) ℂ (HT (TopCat.of (ComplexPoint Zsub[X.over,I])) q)
  hUnitX : ∃ i, bX 0 i = unitClassT (TopCat.of (ComplexPoint X.over))
  hUnitZ : ∃ i, bZ 0 i = unitClassT (TopCat.of (ComplexPoint Zsub[X.over,I]))
  /-- The size of the equivariant frame. -/
  size : ℕ
  /-- The equivariant frame. -/
  frame : MasterEquivariantFrame X I gKir size
  /-- The Fourier parameter space. -/
  param : MasterFourierParameterSpace X I r hr hcodim gKir
    (fun (a : Fin size ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ))
  /-- The index of the unit of the frame. -/
  one : Fin size
  hOne : frame.basis one = 1
  hParam : GeometricFourierUnitFactorization X I r hr hcodim gKir size frame.basis one
    frame.degree param
  [fintypeIdx : Fintype (KIdx(ιX,ιZ,r))]
  [orderIdx : LinearOrder (KIdx(ιX,ιZ,r))]
  [fintypeX : Fintype (Σ q, ιX q)]
  [fintypeZ : Fintype (Σ q, ιZ q)]
  /-- The Kirwan basis. -/
  basis : Module.Basis (KIdx(ιX,ιZ,r)) ℂ (OrdinaryCohomologyRing (ComplexPoint
    (smoothCenterBlowupVariety X I r hr hcodim).over) ℂ)
  basis_eq : ∀ i, basis i = finiteSliceKirwanClasses X I r hr hcodim gKir hKir bX bZ
    (hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm)
    (hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm) i
  /-- The reconstructed coordinates. -/
  coords : KIdx(ιX,ιZ,r) → 𝒮((Sum.elim (fun i => (i.1 : ZMod 2)) (fun i => (i.1 : ZMod 2)) :
      KIdx(ιX,ιZ,r) → ZMod 2),((ampleCurveEnergy X.structureMap ample).comp
        (effectiveNumericalCurveClasses X.structureMap).subtype),LaurentSeries ℂ)
  /-- The comparison matrix, whose values are the columns of the isomorphism. -/
  comparison : Matrix (KIdx(ιX,ιZ,r)) (KIdx(ιX,ιZ,r)) 𝒮((Sum.elim (fun i => (i.1 : ZMod 2))
      (fun i => (i.1 : ZMod 2)) : KIdx(ιX,ιZ,r) → ZMod 2),((ampleCurveEnergy X.structureMap ample).comp
        (effectiveNumericalCurveClasses X.structureMap).subtype),LaurentSeries (LaurentPolynomial ℂ))
  /-- The shifted block fundamental matrix. -/
  fundamental : Matrix (KIdx(ιX,ιZ,r)) (KIdx(ιX,ιZ,r)) 𝒮((Sum.elim (fun i => (i.1 : ZMod 2))
      (fun i => (i.1 : ZMod 2)) : KIdx(ιX,ιZ,r) → ZMod 2),((ampleCurveEnergy X.structureMap ample).comp
        (effectiveNumericalCurveClasses X.structureMap).subtype),LaurentSeries (LaurentPolynomial ℂ))
  input : IritaniReconstructionInputSeries X I r hr hcodim gKir ample ω hKir bX bZ hUnitX hUnitZ
    frame param one hOne hParam basis coords comparison fundamental

attribute [instance] KirwanReconstruction.fintypeIdx KirwanReconstruction.orderIdx
  KirwanReconstruction.fintypeX KirwanReconstruction.fintypeZ

end HodgeAtoms
