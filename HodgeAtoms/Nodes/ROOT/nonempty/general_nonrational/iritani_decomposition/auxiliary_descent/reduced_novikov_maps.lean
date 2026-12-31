module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.laurent_coefficient_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.coefficient_extension_api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
public import Mathlib.CategoryTheory.Monoidal.Ring

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped BigOperators Classical DirectSum TensorProduct

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
  (AmpleRealDivisorClass)
open CurveEnergyAndConeFiltrations

set_option quotPrecheck false in
local notation "Base" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "Center[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
set_option quotPrecheck false in
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing

set_option cleanup.letToHave false in
/-- The reduced Novikov coefficient maps for the blowup, the base and the center.

For every smooth connected projective complex variety `X` and smooth connected closed
subvariety `Z ⊂ X` of codimension `r ≥ 2`, the Novikov coefficient maps on the actual Novikov
monomials are the maps of `coefficientExtensions` and `centerCoefficientExtension`:
`Q̃^d̃ ↦ Q^{φ_*d̃}(y⁻¹S)^{D·d̃}` on the blowup `X̃`, `Q^d ↦ Q^d` on the base `X`, and
`Q_Z^d ↦ Q^{ι_*d}𝔮^{-ρ·d/(r-1)}` on the center `Z`, with `ρ = c₁(N_{Z/X})`. As the ring
extensions and the coefficient homomorphism of those sources they continue to the Laurent
completions `QDM(Y)^La`: every completed element is a finite sum of homogeneous elements, and
the center map carries no injectivity requirement. For `X` and `X̃` the continuation is the
composition of the coefficient map into `R_Y(b)` with the coefficient embedding
`R_Y(b) → A` into the common Laurent algebra `A` of `blowupCoefficientRings`, giving maps
into `A` with the same monomial and finite-sum substitution formulas; for `Z` the center
map already lands in `A`. Lean states the identification as the three
equalities/definitions of the maps together with the finite-sum substitution specifications. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.reduced_novikov_maps"]
theorem reducedNovikovMaps
    (X Z : SmoothProjectiveComplexVariety)
    (I : X.over.left.IdealSheafData) [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ X.over.hom))
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I)
    (ω : AmpleRealDivisorClass DeformationCenter[X.over,I].blowUp) :
  let Xt : SmoothProjectiveComplexVariety := smoothCenterBlowupVariety X I r hr hcodim
  letI : IsIntegral I.blowUp := Xt.isIntegral
  let lat := coefficientCurveLattice X I r hr hcodim g
  let Λ := coefficientLatticeType X
  let CX : AddSubmonoid Λ := coefficientConeX X I r hr hcodim g
  let CXt : AddSubmonoid Λ := coefficientConeXt X I r hr hcodim g
  ∀ (ℓX : Λ →+ ℝ) (hℓX : ∀ x ∈ CX, x ≠ 0 → 0 < ℓX x) (hiX : coefficientInteriorDual CX ℓX)
    (ℓXt : Λ →+ ℝ) (hℓXt : ∀ x ∈ CXt, x ≠ 0 → 0 < ℓXt x) (hiXt : coefficientInteriorDual CXt ℓXt)
    (d : {a : ℕ // 0 < a} → ℕ)
    (AX : InvertibleSheaf X.scheme) (hAX : IsAmple X.scheme AX)
    (AXt : InvertibleSheaf Xt.scheme) (hAXt : IsAmple Xt.scheme AXt)
    (LX : ℕ) (φX : Module.Basis (Fin (LX + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n)))
    (eX : Fin (LX + 1) → ℕ) (hφX : ∀ i, ∃ a, φX i = DirectSum.of _ (eX i) a)
    (hunitX : φX 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint X.over))))
    (jX : Fin (LX + 1) → {a : ℕ // 0 < a}) (hjX : StrictMono jX)
    (hdegreeX : ∀ i, d (jX i) = eX i)
    (LXt : ℕ) (φXt : Module.Basis (Fin (LXt + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Xt.over)) n)))
    (eXt : Fin (LXt + 1) → ℕ) (hφXt : ∀ i, ∃ a, φXt i = DirectSum.of _ (eXt i) a)
    (hunitXt : φXt 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Xt.over))))
    (jXt : Fin (LXt + 1) → {a : ℕ // 0 < a}) (hjXt : StrictMono jXt)
    (hdegreeXt : ∀ i, d (jXt i) = eXt i)
    (N : FiniteLocallyFreeSheaf.FixedRank Z.scheme r)
    (hN : Nonempty (N.1.obj ≅ SheafOfModules.dual
      (Scheme.Hom.conormal (eZ.hom.left ≫ I.subschemeι)).obj))
    (AZ : InvertibleSheaf Z.scheme) (hAZ : IsAmple Z.scheme AZ)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
    (e : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (e i) a)
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Z.over))))
    (j : Fin (L + 1) → {a : ℕ // 0 < a}) (hj : StrictMono j)
    (hd : ∀ i, d (j i) = e i),
    let targets := blowupCoefficientRings ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt d
    let FZ := centerCoefficientExtensionHom X Z I eZ r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω N hN AZ hAZ L φ e hφ hunit
      d j hj.injective hd ℓX hℓX ℓXt hℓXt
    let eta := coefficientExtensions X I r hr hcodim g ω
      ℓX hℓX hiX ℓXt hℓXt hiXt d AX hAX AXt hAXt
      LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt
    (coefficientExtensionsSpec X I r hr hcodim g ω
      ℓX hℓX hiX ℓXt hℓXt hiXt d AX hAX AXt hAXt
      LX φX eX hφX hunitX jX hjX.injective hdegreeX LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt) ∧
    (∃ FX : actualZBulkSeriesRing X AX hAX LX φX eX hφX hunitX →+* targets.2.2.2.1,
      ∃ FXt : actualZBulkSeriesRing Xt AXt hAXt LXt φXt eXt hφXt hunitXt →+* targets.2.2.2.1,
        FX = (((targets.2.2.2.2.2.2.1).1.hom).toRingHom).comp eta.1 ∧
        FXt = (((targets.2.2.2.2.2.2.2.1).1.hom).toRingHom).comp eta.2) ∧
    (∃ π : (effectiveNumericalCurveClasses Z.over.hom) →+ lat.2.1.1,
      ∃ (laur : LaurentGradedCompletionData ℂ 2 (if Even (r : ℤ) then -2 else -1))
        (wt : lat.2.1.1 →+ ℝ) (hwt : ∀ q, 0 ≤ wt q),
        let tgt := @coneBulkGradedCompletion ℂ inferInstance
          laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 laur.2.2.2.2.2.1
          laur.2.2.2.2.2.2.1 laur.2.2.2.2.2.2.2.2.1 lat.2.1.1 inferInstance
          (lat.1.2.2.2.comp lat.2.1.1.subtype) wt hwt d
        laur = laurentGradedCompletion ℂ 2 (by decide)
            (if Even (r : ℤ) then -2 else -1)
            (by split_ifs <;> decide) ∧
        IsBlowupAmpleCurveWeight ℂ X.over I r hr hcodim
          (standardProjectiveLineScalingAction Base) g ω wt ∧
        centerLaurentSeriesSubstitutionSpec Z AZ hAZ L φ e hφ hunit d j hj.injective hd
          lat.2.1.1 (lat.1.2.2.2.comp lat.2.1.1.subtype) wt
          (if Even (r : ℤ) then -2 else -1) laur tgt π
          ((if Even (r : ℤ) then (1 : ℤ) else 2) •
            ((degreeOnNumericalQuotient Z.over.hom
              ((FiniteLocallyFreeSheaf.determinant Z.scheme r).obj N)).comp
              (effectiveNumericalCurveClasses Z.over.hom).subtype))
          (targets.2.2.2.1) FZ) := by
  intro Xt lat Λ CX CXt ℓX hℓX hiX ℓXt hℓXt hiXt d AX hAX AXt hAXt
  intro LX φX eX hφX hunitX jX hjX hdegreeX LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt
  intro N hN AZ hAZ L φ e hφ hunit j hj hd targets FZ eta
  letI : IsIntegral I.blowUp := Xt.isIntegral
  refine ⟨?_, ?_, ?_⟩
  · exact coefficientExtensionsSpec_proof X I r hr hcodim g ω
      ℓX hℓX hiX ℓXt hℓXt hiXt d AX hAX AXt hAXt
      LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt
  · exact ⟨_, _, rfl, rfl⟩
  · obtain ⟨π, laur, wt, hwt, hlaur, hweight, _, _, hF⟩ :=
      centerCoefficientExtensionHom_spec X Z I eZ r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω N hN AZ hAZ L φ e hφ hunit
        d j hj.injective hd ℓX hℓX ℓXt hℓXt
    exact ⟨π, laur, wt, hwt, hlaur, hweight, hF⟩

end HodgeAtoms
