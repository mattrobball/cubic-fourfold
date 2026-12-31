module

public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.api
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.center_laurent_operators_presented
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.quantum_module_of_coefficient_operators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.degree_two_center_specialization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_vector_bundle_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_character
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterFixedInclusion_equivariant
public import Mathlib.Algebra.Category.AlgCat.FilteredColimits
public import Mathlib.Algebra.Category.Ring.FilteredColimitsLocal
public import Mathlib.AlgebraicGeometry.LimitsOver
public import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteMultiequalizer
public import Mathlib.CategoryTheory.Limits.Weighted.HasWeightedLimit
public import Mathlib.CategoryTheory.MarkovCategory.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits
public import Mathlib.Data.ZMod.Units
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class

public section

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

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

attribute [local irreducible] blowupCoefficientRings in
attribute [local irreducible] Scheme.IdealSheafData.blowUp equivariantCurveLattice in
set_option cleanup.letToHave false in
/-- The formal Laurent quantum D-module of the center `Z`: the scalar extension of its actual
quantum D-module along the center coefficient homomorphism, on `H*(Z; ℂ) ⊗ A`. It records the
mapped quantum product, the bulk and `z` connections, the divisor connection
`D_ξ + z⁻¹ κ_Z(ξ) ⋆`, and the pairing `∫_Z f(-z) ∪ g(z)`. A connection output represents an
element of the target with a formal factor `z⁻¹` removed. The topology, coordinates and
coefficient operators are supplied with their center presentation condition. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module"]
noncomputable def centerLaurentQuantumModule
    (X Z : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ X.over.hom))
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over Base), ModObj T.X Pline)
    (g : degenerationGeometry X.over I model)
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass (masterBlowupCentre X.over I).blowUp)
    (N : FiniteLocallyFreeSheaf.FixedRank Z.scheme r)
    (hN : Nonempty (N.1.obj ≅ SheafOfModules.dual
      (Scheme.Hom.conormal (eZ.hom.left ≫ I.subschemeι)).obj))
    (AZ : InvertibleSheaf Z.scheme) (hAZ : IsAmple Z.scheme AZ)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
    (e : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (e i) a)
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Z.over))))
    (d : {a : ℕ // 0 < a} → ℕ)
    (j : Fin (L + 1) → {a : ℕ // 0 < a}) (hj : StrictMono j)
    (hd : ∀ i, d (j i) = e i) :
    let NX := oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)
    let lat := equivariantCurveLattice (K := ℂ) ℂ X.over I r hr hcodim model g
    ∀ (φX : (NX × (Fin 3 → ℤ)) →+ ℝ) (hφX : ∀ x ∈ lat.2.1.2.1, x ≠ 0 → 0 < φX x)
      (φXt : (NX × (Fin 3 → ℤ)) →+ ℝ) (hφXt : ∀ x ∈ lat.2.1.2.2, x ≠ 0 → 0 < φXt x),
    let A : AlgCat.{0} ℂ := (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim model g ω
      φX hφX φXt hφXt d).2.2.2.1
    (τ : TopologicalSpace A) → (z a : A) →
    (Q : ↥(equivariantCurveLattice (K := ℂ) ℂ X.over I r hr hcodim model g).2.1.1 → A) →
    (b : {k : ℕ // 0 < k} → A) →
    @LaurentConeBulkOperators A _ _ τ
      ↥(equivariantCurveLattice (K := ℂ) ℂ X.over I r hr hcodim model g).2.1.1 _ d z a Q b →
    CenterLaurentOperatorsPresented X Z I eZ r hr hcodim model g ω N hN
      AZ hAZ L φ e hφ hunit d j hj.injective hd φX hφX φXt hφXt τ z a Q b →
    let H := ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Z.over)) n
    let U := H ⊗[ℂ] A
    let Ξ : Type :=
      letI : ModObj (Grp.X Ttor) W[X.over,I] := gKir.action
      letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X.over,I]) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
      letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI := complexPoint_continuousSMul W[X.over,I]
      borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2
    (U →ₗ[ℂ] U →ₗ[ℂ] U) × (Fin (L + 1) → U → U) × (U → U) × (Ξ → U → U) ×
      (U →ₗ[ℂ] U →ₗ[ℂ] A) := by
  intro NX lat φX hφX φXt hφXt A τ z a Q b ops _hpresentation H U Ξ
  letI : ModObj (Grp.X Ttor) W[X.over,I] := gKir.action
  letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
    complexPoint_continuousSMul W[X.over,I]
  -- The center coefficient map and the presentation of its target.
  let F : actualZBulkSeriesRing Z AZ hAZ L φ e hφ hunit →+* A :=
    centerCoefficientExtensionHom X Z I eZ r hr hcodim model g ω N hN AZ hAZ L φ e hφ hunit
      d j hj.injective hd φX hφX φXt hφXt
  letI : TopologicalSpace A := τ
  -- The degree-two specialization `κ_Z` at the normal first Chern class.
  let dZ := TopologicalSpace.dim Z.over.left
  letI : SmoothOfRelativeDimension dZ Z.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left) Z.over.hom)
  letI : SecondCountableTopology (ComplexPoint Z.over) :=
    AlgebraicGeometry.ComplexPoint.secondCountableTopology (X := Z.over)
  let ρ := complexIntegralClass (TopCat.of (ComplexPoint Z.over)) 2
    (algebraicVectorBundleFirstChernClass Z.over dZ r N)
  let iZ : Z.over ⟶ W[X.over,I] := eZ.hom ≫ gKir.centerComponent
  have hfix (t : ℂˣ) (z : ComplexPoint Z.over) :
      t • Point.map iZ z = Point.map iZ z :=
    (masterFixedInclusion_equivariant gKir (eZ.hom ≫ coprod.inr) (iF := iZ)
      (by simp only [iZ, Category.assoc, coprod.inr_desc]) t z).symm
  let κH := kappaZ Z.over W[X.over,I] iZ hfix ρ r hr
  let compare :=
    ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 2).mapIso
      (bettiHcCochainIso ℂ (TopCat.of (ComplexPoint Z.over)))).toLinearEquiv
  let κ (ξ : Ξ) := compare (ConcreteCategory.hom κH ξ)
  -- The common Novikov weight of `ξ`, read on the curve monoid and on the Laurent variable,
  -- whose `s`-th power is the lattice monomial `y⁻¹S`.
  let unpack : (NX × (Fin 3 → ℤ)) →+ MasterCurveCoordinate NX :=
    (MasterCurveCoordinate.finAddEquiv NX).symm.toAddMonoidHom
  let weight (ξ : Ξ) : (NX × (Fin 3 → ℤ)) →+ ℂ :=
    (masterNumericalCharacter W[X.over,I] ξ
      (masterNumericalPairingKernel X.over I r hr hcodim gKir ξ)).comp
      ((masterCurveCoordinates X.over I r hr hcodim gKir).symm.toAddMonoidHom.comp unpack)
  let s := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
  let χ (ξ : Ξ) : lat.2.1.1 →+ ℂ := (weight ξ).comp lat.2.1.1.subtype
  let w (ξ : Ξ) : ℂ := weight ξ (0, ![0, -1, 1]) / (s : ℂ)
  exact quantumModuleOfCoefficientOperators Z AZ hAZ L φ e hφ hunit A F d j ops κ χ w

end HodgeAtoms
