module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.stride_conjuncts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.connection_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.xy_free_clause
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.xy_free_clause.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.xy_support

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_connection_formulas.curve_derivation_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_connection_formulas.entry_free

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped BigOperators Classical DirectSum TensorProduct MonObj AlgebraicGeometry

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
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I

section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] oneCycleGroup
attribute [local irreducible] equivariantCurveLattice laurentQuantumModules
attribute [local irreducible] blowupTargetCompletion blowupLaurent coneBulkCoefficient
attribute [local irreducible] degreewiseBulkCoordinateCompletion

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
  (db : {a : ℕ // 0 < a} → ℕ)

local notation "𝔸" => (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.1

local notation "X̃" => smoothCenterBlowupVariety X I r hr hcodim

set_option cleanup.letToHave false in
/-- Both comparison matrices are supported on infinity classes by commutation
with the two character derivations. -/
theorem iritaniComparisonSupport
    (grading : ℤ × ZMod 2 → Submodule ℂ 𝔸) [GradedRing grading]
    [SupercommutativeAlgebra 𝔸 grading]
    (𝒜 : ZMod 2 → Submodule ℂ 𝔸) [GradedAlgebra 𝒜]
    (F : ℕ → Ideal 𝔸)
    (hstruct : IsActualConeBulkStructure (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db).2.2.2
      (((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B))
        (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
          (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db))))
      grading 𝒜 F)
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hKir : DegenerationHyperplaneClasses gKir)
    (hg : g = masterDegenerationGeometryStandard gKir)
    (AX : InvertibleSheaf X.scheme) (hAX : IsAmple X.scheme AX)
    (AXt : InvertibleSheaf (X̃).scheme) (hAXt : IsAmple (X̃).scheme AXt)
    (LX : ℕ) (φX : Module.Basis (Fin (LX + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n)))
    (eX : Fin (LX + 1) → ℕ) (hφX : ∀ i, ∃ a, φX i = DirectSum.of _ (eX i) a)
    (hunitX : φX 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint X.over))))
    (jX : Fin (LX + 1) → {a : ℕ // 0 < a}) (hjX : StrictMono jX)
    (hdegreeX : ∀ i, db (jX i) = eX i)
    (LXt : ℕ) (φXt : Module.Basis (Fin (LXt + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint (X̃).over)) n)))
    (eXt : Fin (LXt + 1) → ℕ) (hφXt : ∀ i, ∃ a, φXt i = DirectSum.of _ (eXt i) a)
    (hunitXt : φXt 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint (X̃).over))))
    (jXt : Fin (LXt + 1) → {a : ℕ // 0 < a}) (hjXt : StrictMono jXt)
    (hdegreeXt : ∀ i, db (jXt i) = eXt i)
    (AZ : InvertibleSheaf Z.scheme) (hAZ : IsAmple Z.scheme AZ)
    (LZ : ℕ) (φZ : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
    (eC : Fin (LZ + 1) → ℕ) (hφZ : ∀ i, ∃ a, φZ i = DirectSum.of _ (eC i) a)
    (hunitZ : φZ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Z.over))))
    (jZ : Fin (LZ + 1) → {a : ℕ // 0 < a}) (hjZ : StrictMono jZ)
    (hdZ : ∀ i, db (jZ i) = eC i)
    (τA : TopologicalSpace 𝔸) (z a : 𝔸)
    (Q : ↥(equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.1 → 𝔸)
    (b : {k : ℕ // 0 < k} → 𝔸)
    (hpres : CenterLaurentOperatorsPresented X Z I eZ r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω N hN AZ hAZ LZ φZ eC hφZ hunitZ
      db jZ hjZ.injective hdZ ℓX hℓX ℓXt hℓXt τA z a Q b)
    (ops : @LaurentConeBulkOperators 𝔸 _ _ τA
      ↥(equivariantCurveLattice ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g).2.1.1 _ db z a Q b)
    (D : IritaniDecompositionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ hg hstruct)
    (hxy : IritaniXYFreeClause X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
    grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
    LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective
    hdZ τA z a Q b hpres ops hg hstruct D) :
    let tc := blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db
    let toCompletion := (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)).toAlgEquiv
    let laurCoeff := (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2
    let basisX := (quantumPoincareBasis X φX).1
    let basisXt := (quantumPoincareBasis (X̃) φXt).1
    let basisZ := (quantumPoincareBasis Z φZ).1
    let coordX i f := TensorProduct.lid ℂ 𝔸 (LinearMap.rTensor 𝔸 (basisX.coord i) f)
    let coordXt i f := TensorProduct.lid ℂ 𝔸 (LinearMap.rTensor 𝔸 (basisXt.coord i) f)
    let coordZ i f := TensorProduct.lid ℂ 𝔸 (LinearMap.rTensor 𝔸 (basisZ.coord i) f)
    (∀ α l (c : tc.1), ¬ (c.val.2 0 = 0 ∧ c.val.2 1 = 0) → ∀ mb m k,
      laurCoeff m k (coneBulkCoefficient tc.2.2.2 c mb
        (toCompletion (coordX l (D.2.2.1 (basisXt α ⊗ₜ[ℂ] (1 : 𝔸))).1))) = 0) ∧
    (∀ α j l (c : tc.1), ¬ (c.val.2 0 = 0 ∧ c.val.2 1 = 0) → ∀ mb m k,
      laurCoeff m k (coneBulkCoefficient tc.2.2.2 c mb
        (toCompletion (coordZ l ((D.2.2.1 (basisXt α ⊗ₜ[ℂ] (1 : 𝔸))).2 j)))) = 0)
    ∧ (∀ l α (c : tc.1), ¬ (c.val.2 0 = 0 ∧ c.val.2 1 = 0) → ∀ mb m k,
      laurCoeff m k (coneBulkCoefficient tc.2.2.2 c mb
        (toCompletion (coordXt α (D.2.2.1.symm (basisX l ⊗ₜ[ℂ] (1 : 𝔸), 0))))) = 0)
    ∧ (∀ j l α (c : tc.1), ¬ (c.val.2 0 = 0 ∧ c.val.2 1 = 0) → ∀ mb m k,
      laurCoeff m k (coneBulkCoefficient tc.2.2.2 c mb
        (toCompletion (coordXt α (D.2.2.1.symm (0, Pi.single j (basisZ l ⊗ₜ[ℂ] (1 : 𝔸))))))) = 0) := by
  intro tc toCompletion laurCoeff basisX basisXt basisZ coordX coordXt coordZ
  letI : TopologicalSpace 𝔸 := τA
  have H := (IritaniXYFreeClause_iff X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
    grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
    LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective
    hdZ τA z a Q b hpres ops hg hstruct D).mp hxy
  have hs := presentedEulerSupport_of_xyFree X Z I eZ r hr hcodim g ω N hN
    AZ hAZ LZ φZ eC hφZ hunitZ db jZ hjZ hdZ ℓX hℓX ℓXt hℓXt τA z a Q b hpres ops gKir hg

  have hnot (c : tc.1) (hc : ¬ (c.val.2 0 = 0 ∧ c.val.2 1 = 0)) :
      ¬ ∃ d : effectiveNumericalCurveClasses X.over.hom, c.val = (d.val, 0) := by
    rintro ⟨d, hd⟩
    apply hc
    rw [hd]
    exact ⟨rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α l c hc
    refine hs (coordX l (D.2.2.1 (basisXt α ⊗ₜ[ℂ] (1 : 𝔸))).1) ?_ c (hnot c hc)
    intro χ hχ
    have h := lTensor_eq_zero_of_decomposition (ops.curveDerivation χ 0)
      (curveDerivation_one ops χ 0) D.2.2.1.toAddEquiv (H χ hχ).2.2
    unfold coordX
    rw [curveDerivation_lid_rTensor_coord ops basisX l χ]
    exact (congrArg (fun v => TensorProduct.lid ℂ 𝔸 (LinearMap.rTensor 𝔸 (basisX.coord l) v))
      (h.1 (basisXt α))).trans (by rw [map_zero, map_zero])
  · intro α j l c hc
    refine hs (coordZ l ((D.2.2.1 (basisXt α ⊗ₜ[ℂ] (1 : 𝔸))).2 j)) ?_ c (hnot c hc)
    intro χ hχ
    have h := lTensor_eq_zero_of_decomposition (ops.curveDerivation χ 0)
      (curveDerivation_one ops χ 0) D.2.2.1.toAddEquiv (H χ hχ).2.2
    unfold coordZ
    rw [curveDerivation_lid_rTensor_coord ops basisZ l χ]
    exact (congrArg (fun v => TensorProduct.lid ℂ 𝔸 (LinearMap.rTensor 𝔸 (basisZ.coord l) v))
      (h.2.1 (basisXt α) j)).trans (by rw [map_zero, map_zero])
  · intro l α c hc
    refine hs (coordXt α (D.2.2.1.symm (basisX l ⊗ₜ[ℂ] (1 : 𝔸), 0))) ?_ c (hnot c hc)
    intro χ hχ
    have h := lTensor_eq_zero_of_decomposition (ops.curveDerivation χ 0)
      (curveDerivation_one ops χ 0) D.2.2.1.toAddEquiv (H χ hχ).2.2
    unfold coordXt
    rw [curveDerivation_lid_rTensor_coord ops basisXt α χ]
    exact (congrArg (fun v => TensorProduct.lid ℂ 𝔸 (LinearMap.rTensor 𝔸 (basisXt.coord α) v))
      (h.2.2.1 (basisX l))).trans (by rw [map_zero, map_zero])
  · intro j l α c hc
    refine hs (coordXt α (D.2.2.1.symm (0, Pi.single j (basisZ l ⊗ₜ[ℂ] (1 : 𝔸))))) ?_ c (hnot c hc)
    intro χ hχ
    have h := lTensor_eq_zero_of_decomposition (ops.curveDerivation χ 0)
      (curveDerivation_one ops χ 0) D.2.2.1.toAddEquiv (H χ hχ).2.2
    unfold coordXt
    rw [curveDerivation_lid_rTensor_coord ops basisXt α χ]
    exact (congrArg (fun v => TensorProduct.lid ℂ 𝔸 (LinearMap.rTensor 𝔸 (basisXt.coord α) v))
      (h.2.2.2 j (basisZ l))).trans (by rw [map_zero, map_zero])

end

end HodgeAtoms
