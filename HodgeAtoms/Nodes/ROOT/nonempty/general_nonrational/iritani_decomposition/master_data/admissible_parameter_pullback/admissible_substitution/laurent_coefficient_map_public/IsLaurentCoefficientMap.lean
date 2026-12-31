module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension
public import TauCeti.CategoryTheory.Comma.Over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.laurent_coefficient_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry

namespace HodgeAtoms

open BlowupCoefficientRings CurveEnergyAndConeFiltrations
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
  (AmpleRealDivisorClass)

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I


section

variable (X Z : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ X.over.hom))
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I)
    (ω : AmpleRealDivisorClass DeformationCenter[X.over,I].blowUp)
    (N : FiniteLocallyFreeSheaf.FixedRank Z.scheme r)
    (hN : Nonempty (N.1.obj ≅ SheafOfModules.dual
      (Scheme.Hom.conormal (eZ.hom.left ≫ I.subschemeι)).obj))
    (ℓX : ((oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
        (Fin 3 → ℤ)) →+ ℝ)
    (hℓX : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.2.1, x ≠ 0 → 0 < ℓX x)
    (hiX : ℓX ∈ @interior _
      (TopologicalSpace.induced (fun f : _ →+ ℝ => (f : _ → ℝ)) inferInstance)
      {f | ∀ c : (equivariantCurveLattice ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g).2.1.2.1, 0 ≤ f c.val})
    (ℓXt : ((oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
        (Fin 3 → ℤ)) →+ ℝ)
    (hℓXt : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.2.2, x ≠ 0 → 0 < ℓXt x)
    (hiXt : ℓXt ∈ @interior _
      (TopologicalSpace.induced (fun f : _ →+ ℝ => (f : _ → ℝ)) inferInstance)
      {f | ∀ c : (equivariantCurveLattice ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g).2.1.2.2, 0 ≤ f c.val})
    (d : {a : ℕ // 0 < a} → ℕ)

local notation "Acoef" => (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt d).2.2.2.1

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing in
attribute [local irreducible] Scheme.IdealSheafData.blowUp in
/-- `F` is the actual completed coefficient map of the Laurent quantum module of `Y`, for
`Y` one of `X`, its blowup along `I`, or the center `Z`, into the common coefficient algebra. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.laurent_coefficient_map"]
inductive IsLaurentCoefficientMap :
    (Y : SmoothProjectiveComplexVariety) →
    (E : InvertibleSheaf Y.scheme) → (hE : IsAmple Y.scheme E) → (L : ℕ) →
    (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))) →
    (e : Fin (L + 1) → ℕ) → (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (e i) a) →
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Y.over)))) →
    (actualZBulkSeriesRing Y E hE L φ e hφ hunit →+* Acoef) → Prop
  | ofX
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
      IsLaurentCoefficientMap X AX hAX LX φX eX hφX hunitX
        ((((blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
            (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt d
            ).2.2.2.2.2.2.1).1.hom).toRingHom.comp
          (coefficientExtensions X I r hr hcodim g ω ℓX hℓX hiX ℓXt hℓXt hiXt d
            AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
            LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt).1)
  | ofBlowup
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
      IsLaurentCoefficientMap (smoothCenterBlowupVariety X I r hr hcodim)
        AXt hAXt LXt φXt eXt hφXt hunitXt
        ((((blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
            (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt d
            ).2.2.2.2.2.2.2.1).1.hom).toRingHom.comp
          (coefficientExtensions X I r hr hcodim g ω ℓX hℓX hiX ℓXt hℓXt hiXt d
            AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
            LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt).2)
  | ofCenter
      (AZ : InvertibleSheaf Z.scheme) (hAZ : IsAmple Z.scheme AZ)
      (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
        Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
      (e : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (e i) a)
      (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
        (TopCat.of (ComplexPoint Z.over))))
      (j : Fin (L + 1) → {a : ℕ // 0 < a}) (hj : Function.Injective j)
      (hd : ∀ i, d (j i) = e i) :
      IsLaurentCoefficientMap Z AZ hAZ L φ e hφ hunit
        (centerCoefficientExtensionHom X Z I eZ r hr hcodim
          (standardProjectiveLineScalingAction Base) g ω N hN AZ hAZ L φ e hφ hunit
          d j hj hd ℓX hℓX ℓXt hℓXt)

end

end HodgeAtoms
