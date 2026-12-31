module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.coefficient_extension_api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.laurent_coefficient_map
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import Other.AlgebraicTopology.Singular.CohomologyZero
public import Hironaka.Resolution.Algebraic.Hir64.SingleCenterTools
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.kirwan_bulk_coefficient_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.novikov_bulk_substitution_public.novikovBulkSubstitution_exists
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped BigOperators Classical TensorProduct

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
  (AmpleRealDivisorClass)

local notation "Base" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "Center[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
set_option quotPrecheck false in
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I

@[expose] public section

attribute [local irreducible] Scheme.IdealSheafData.blowUp blowupCoefficientRings actualZBulkSeriesRing in
set_option cleanup.letToHave false in
/-- The coefficient substitutions from the Novikov and signed bulk series of
the variety and its blowup into their respective blowup coefficient rings.
The Kirwan coordinates send a blowup class to its pushforward and the
(y^{-1}S) exponent given by its exceptional-divisor intersection. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions"]
noncomputable def coefficientExtensions
    (X : SmoothProjectiveComplexVariety)
    (I : X.over.left.IdealSheafData) [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I)
    (ω : AmpleRealDivisorClass DeformationCenter[X.over,I].blowUp)
    (ℓX : coefficientLatticeType X →+ ℝ)
    (hℓX : ∀ x ∈ coefficientConeX X I r hr hcodim g, x ≠ 0 → 0 < ℓX x)
    (_hiX : coefficientInteriorDual (coefficientConeX X I r hr hcodim g) ℓX)
    (ℓXt : coefficientLatticeType X →+ ℝ)
    (hℓXt : ∀ x ∈ coefficientConeXt X I r hr hcodim g, x ≠ 0 → 0 < ℓXt x)
    (_hiXt : coefficientInteriorDual (coefficientConeXt X I r hr hcodim g) ℓXt)
    (d : {a : ℕ // 0 < a} → ℕ)
    (AX : InvertibleSheaf X.scheme) (hAX : IsAmple X.scheme AX)
    (AXt : InvertibleSheaf (smoothCenterBlowupVariety X I r hr hcodim).scheme)
    (hAXt : IsAmple (smoothCenterBlowupVariety X I r hr hcodim).scheme AXt)
    (LX : ℕ) (φX : Module.Basis (Fin (LX + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n)))
    (eX : Fin (LX + 1) → ℕ) (hφX : ∀ i, ∃ a, φX i = DirectSum.of _ (eX i) a)
    (hunitX : φX 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint X.over))))
    (jX : Fin (LX + 1) → {a : ℕ // 0 < a}) (_hjX : Function.Injective jX)
    (_hdegreeX : ∀ i, d (jX i) = eX i)
    (LXt : ℕ) (φXt : Module.Basis (Fin (LXt + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of
        (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over)) n)))
    (eXt : Fin (LXt + 1) → ℕ) (hφXt : ∀ i, ∃ a, φXt i = DirectSum.of _ (eXt i) a)
    (hunitXt : φXt 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over))))
    (jXt : Fin (LXt + 1) → {a : ℕ // 0 < a}) (_hjXt : Function.Injective jXt)
    (_hdegreeXt : ∀ i, d (jXt i) = eXt i) :
  let Xt : SmoothProjectiveComplexVariety := smoothCenterBlowupVariety X I r hr hcodim
  let targets := blowupCoefficientRings ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt d
  (actualZBulkSeriesRing X AX hAX LX φX eX hφX hunitX →+* targets.2.1) ×
    (actualZBulkSeriesRing Xt AXt hAXt LXt φXt eXt hφXt hunitXt →+* targets.2.2.1) := by
  intro _ _
  let Xt : SmoothProjectiveComplexVariety := smoothCenterBlowupVariety X I r hr hcodim
  letI : IsIntegral I.blowUp := Xt.isIntegral
  let Λ := coefficientLatticeType X
  let degree : Λ →+ ℤ := (coefficientCurveLattice X I r hr hcodim g).1.2.2.2
  let CX := coefficientConeX X I r hr hcodim g
  let CXt := coefficientConeXt X I r hr hcodim g
  let targets := blowupCoefficientRings ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt d
  let wX := ℓX.comp CX.subtype
  let wXt := ℓXt.comp CXt.subtype
  let nonnegX (x : CX) : 0 ≤ wX x := coefficientWeightNonneg hℓX x
  let nonnegXt (x : CXt) : 0 ≤ wXt x := coefficientWeightNonneg hℓXt x
  let data := kirwanBulkCoefficientData X I r hr hcodim g ω
    ℓX hℓX _hiX ℓXt hℓXt _hiXt d nonnegX nonnegXt
  let κX := data.choose
  let κXt := data.choose_spec.choose
  let facts := data.choose_spec.choose_spec
  let injX := facts.1
  let injXt := facts.2.1
  let degreeX := facts.2.2.1
  let degreeXt := facts.2.2.2.1
  let finiteX := facts.2.2.2.2.1
  let finiteXt := facts.2.2.2.2.2.1
  let rings := facts.2.2.2.2.2.2.1
  refine ⟨?_, ?_⟩
  · exact (novikovBulkSubstitution_exists X AX hAX LX φX eX hφX hunitX d jX _hjX _hdegreeX
      CX (degree.comp CX.subtype) wX nonnegX κX injX finiteX degreeX targets.2.1 rings.1).exists.choose
  · exact (novikovBulkSubstitution_exists Xt AXt hAXt LXt φXt eXt hφXt hunitXt d jXt _hjXt _hdegreeXt
      CXt (degree.comp CXt.subtype) wXt nonnegXt κXt injXt finiteXt degreeXt
      targets.2.2.1 rings.2).exists.choose

end

attribute [local irreducible] Scheme.IdealSheafData.blowUp blowupCoefficientRings actualZBulkSeriesRing in
set_option cleanup.letToHave false in
/-- Geometric monomial and completed-substitution specification of the two
projections of `coefficientExtensions`, and of their Laurent continuations.
The blowup projection is the completed Novikov bulk substitution of the blowup
along its Kirwan coordinate map into the blowup coefficient ring, and the base
projection is the completed Novikov bulk substitution of the base along its
Kirwan coordinate map into the base coefficient ring. Composing each projection
with the coefficient embedding of its ring into the common Laurent algebra
`A` gives the same completed substitution formulas in `A`. -/
def coefficientExtensionsSpec
    (X : SmoothProjectiveComplexVariety)
    (I : X.over.left.IdealSheafData) [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I)
    (ω : AmpleRealDivisorClass DeformationCenter[X.over,I].blowUp)
    (ℓX : coefficientLatticeType X →+ ℝ)
    (hℓX : ∀ x ∈ coefficientConeX X I r hr hcodim g, x ≠ 0 → 0 < ℓX x)
    (hiX : coefficientInteriorDual (coefficientConeX X I r hr hcodim g) ℓX)
    (ℓXt : coefficientLatticeType X →+ ℝ)
    (hℓXt : ∀ x ∈ coefficientConeXt X I r hr hcodim g, x ≠ 0 → 0 < ℓXt x)
    (hiXt : coefficientInteriorDual (coefficientConeXt X I r hr hcodim g) ℓXt)
    (d : {a : ℕ // 0 < a} → ℕ)
    (AX : InvertibleSheaf X.scheme) (hAX : IsAmple X.scheme AX)
    (AXt : InvertibleSheaf (smoothCenterBlowupVariety X I r hr hcodim).scheme)
    (hAXt : IsAmple (smoothCenterBlowupVariety X I r hr hcodim).scheme AXt)
    (LX : ℕ) (φX : Module.Basis (Fin (LX + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n)))
    (eX : Fin (LX + 1) → ℕ) (hφX : ∀ i, ∃ a, φX i = DirectSum.of _ (eX i) a)
    (hunitX : φX 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint X.over))))
    (jX : Fin (LX + 1) → {a : ℕ // 0 < a}) (hjX : Function.Injective jX)
    (hdegreeX : ∀ i, d (jX i) = eX i)
    (LXt : ℕ) (φXt : Module.Basis (Fin (LXt + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of
        (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over)) n)))
    (eXt : Fin (LXt + 1) → ℕ) (hφXt : ∀ i, ∃ a, φXt i = DirectSum.of _ (eXt i) a)
    (hunitXt : φXt 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over))))
    (jXt : Fin (LXt + 1) → {a : ℕ // 0 < a}) (hjXt : Function.Injective jXt)
    (hdegreeXt : ∀ i, d (jXt i) = eXt i) : Prop :=
  let Xt : SmoothProjectiveComplexVariety := smoothCenterBlowupVariety X I r hr hcodim
  letI : IsIntegral I.blowUp := Xt.isIntegral
  let Λ := coefficientLatticeType X
  let degree : Λ →+ ℤ := (coefficientCurveLattice X I r hr hcodim g).1.2.2.2
  let CX := coefficientConeX X I r hr hcodim g
  let CXt := coefficientConeXt X I r hr hcodim g
  let targets := blowupCoefficientRings ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt d
  let η := coefficientExtensions X I r hr hcodim g ω
    ℓX hℓX hiX ℓXt hℓXt hiXt d AX hAX AXt hAXt
    LX φX eX hφX hunitX jX hjX hdegreeX LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt
  let wX := ℓX.comp CX.subtype
  let wXt := ℓXt.comp CXt.subtype
  let nonnegX (x : CX) : 0 ≤ wX x := coefficientWeightNonneg hℓX x
  let nonnegXt (x : CXt) : 0 ≤ wXt x := coefficientWeightNonneg hℓXt x
  let data := kirwanBulkCoefficientData X I r hr hcodim g ω
    ℓX hℓX hiX ℓXt hℓXt hiXt d nonnegX nonnegXt
  let κX := data.choose
  let κXt := data.choose_spec.choose
  let facts := data.choose_spec.choose_spec
  let injX := facts.1
  let injXt := facts.2.1
  let degreeX := facts.2.2.1
  let degreeXt := facts.2.2.2.1
  let finiteX := facts.2.2.2.2.1
  let finiteXt := facts.2.2.2.2.2.1
  let rings := facts.2.2.2.2.2.2.1
  (η.2 = (novikovBulkSubstitution_exists Xt AXt hAXt LXt φXt eXt hφXt hunitXt d
      jXt hjXt hdegreeXt CXt (degree.comp CXt.subtype) wXt nonnegXt κXt injXt finiteXt
      degreeXt targets.2.2.1 rings.2).exists.choose) ∧
  (η.1 = (novikovBulkSubstitution_exists X AX hAX LX φX eX hφX hunitX d
      jX hjX hdegreeX CX (degree.comp CX.subtype) wX nonnegX κX injX finiteX
      degreeX targets.2.1 rings.1).exists.choose) ∧
  ((((targets.2.2.2.2.2.2.2.1).1.hom).toRingHom).comp η.2 =
    (((targets.2.2.2.2.2.2.2.1).1.hom).toRingHom).comp
      (novikovBulkSubstitution_exists Xt AXt hAXt LXt φXt eXt hφXt hunitXt d
        jXt hjXt hdegreeXt CXt (degree.comp CXt.subtype) wXt nonnegXt κXt injXt finiteXt
        degreeXt targets.2.2.1 rings.2).exists.choose) ∧
  ((((targets.2.2.2.2.2.2.1).1.hom).toRingHom).comp η.1 =
    (((targets.2.2.2.2.2.2.1).1.hom).toRingHom).comp
      (novikovBulkSubstitution_exists X AX hAX LX φX eX hφX hunitX d
        jX hjX hdegreeX CX (degree.comp CX.subtype) wX nonnegX κX injX finiteX
        degreeX targets.2.1 rings.1).exists.choose)

attribute [local irreducible] Scheme.IdealSheafData.blowUp blowupCoefficientRings actualZBulkSeriesRing in
/-- Both coefficient projections and their Laurent continuations are the
specified completed substitutions. -/
theorem coefficientExtensionsSpec_proof
    (X : SmoothProjectiveComplexVariety)
    (I : X.over.left.IdealSheafData) [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I)
    (ω : AmpleRealDivisorClass DeformationCenter[X.over,I].blowUp)
    (ℓX : coefficientLatticeType X →+ ℝ)
    (hℓX : ∀ x ∈ coefficientConeX X I r hr hcodim g, x ≠ 0 → 0 < ℓX x)
    (hiX : coefficientInteriorDual (coefficientConeX X I r hr hcodim g) ℓX)
    (ℓXt : coefficientLatticeType X →+ ℝ)
    (hℓXt : ∀ x ∈ coefficientConeXt X I r hr hcodim g, x ≠ 0 → 0 < ℓXt x)
    (hiXt : coefficientInteriorDual (coefficientConeXt X I r hr hcodim g) ℓXt)
    (d : {a : ℕ // 0 < a} → ℕ)
    (AX : InvertibleSheaf X.scheme) (hAX : IsAmple X.scheme AX)
    (AXt : InvertibleSheaf (smoothCenterBlowupVariety X I r hr hcodim).scheme)
    (hAXt : IsAmple (smoothCenterBlowupVariety X I r hr hcodim).scheme AXt)
    (LX : ℕ) (φX : Module.Basis (Fin (LX + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n)))
    (eX : Fin (LX + 1) → ℕ) (hφX : ∀ i, ∃ a, φX i = DirectSum.of _ (eX i) a)
    (hunitX : φX 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint X.over))))
    (jX : Fin (LX + 1) → {a : ℕ // 0 < a}) (hjX : Function.Injective jX)
    (hdegreeX : ∀ i, d (jX i) = eX i)
    (LXt : ℕ) (φXt : Module.Basis (Fin (LXt + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of
        (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over)) n)))
    (eXt : Fin (LXt + 1) → ℕ) (hφXt : ∀ i, ∃ a, φXt i = DirectSum.of _ (eXt i) a)
    (hunitXt : φXt 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over))))
    (jXt : Fin (LXt + 1) → {a : ℕ // 0 < a}) (hjXt : Function.Injective jXt)
    (hdegreeXt : ∀ i, d (jXt i) = eXt i) :
    coefficientExtensionsSpec X I r hr hcodim g ω
      ℓX hℓX hiX ℓXt hℓXt hiXt d AX hAX AXt hAXt
      LX φX eX hφX hunitX jX hjX hdegreeX LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt := by
  have projections {U V W Y : Type} (p : U × V) (x : U) (y : V)
      (f : U → W) (g : V → Y) (hp : p = (x, y)) :
      p.2 = y ∧ p.1 = x ∧ g p.2 = g y ∧ f p.1 = f x := by
    subst p
    exact ⟨rfl, rfl, rfl, rfl⟩
  apply projections
  rfl

end HodgeAtoms
