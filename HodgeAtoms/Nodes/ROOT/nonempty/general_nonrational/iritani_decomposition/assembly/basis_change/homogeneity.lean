module

public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.connection_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.parameter_laurent_support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.homogeneity_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.degree_two_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.jacobian_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.xy_free_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.reconstruction_link.is_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution_public.bulkLinearSubstitution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.homogeneity_clause.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.graded_tensor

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
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I
local notation "Zover[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Hℂ[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n


section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] admissibleParameterPullback smoothCenterBlowupVariety
attribute [local irreducible] oneCycleGroup
attribute [local irreducible] equivariantCurveLattice laurentQuantumModules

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
/-- The homogeneity clause passes to decomposition data carried along a graded automorphism. -/
theorem iritaniHomogeneityClause_transport
    (grading : ℤ × ZMod 2 → Submodule ℂ 𝔸) [GradedRing grading]
    [SupercommutativeAlgebra 𝔸 grading]
    (𝒜 : ZMod 2 → Submodule ℂ 𝔸) [GradedAlgebra 𝒜]
    (F : ℕ → Ideal 𝔸)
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
    (_hstruct : IsActualConeBulkStructure (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω db).2.2.2
      (((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B)) (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)))) grading 𝒜 F)
    (ψ : Module.Basis (Fin (LXt + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint (X̃).over)) n)))
    (hψ : ∀ i, ∃ a, ψ i = DirectSum.of _ (eXt i) a)
    (hunitψ : ψ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint (X̃).over))))
    (D : IritaniDecompositionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt ψ eXt hψ hunitψ jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ hg _hstruct)
    (D' : IritaniDecompositionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ hg _hstruct)
    (σ : 𝔸 ≃ₐ[ℂ] 𝔸)
    (hσg : ∀ w p x, x ∈ grading (w, p) → σ x ∈ grading (w, p))
    (hσgi : ∀ w p x, x ∈ grading (w, p) → σ.symm x ∈ grading (w, p))
    (hΨ : ∀ x, D'.2.2.1 (σ.toLinearEquiv.lTensor Hℂ[X̃] x) =
      (σ.toLinearEquiv.lTensor Hℂ[X] (D.2.2.1 x).1,
        fun j => σ.toLinearEquiv.lTensor Hℂ[Z] ((D.2.2.1 x).2 j)))
    (h : IritaniHomogeneityClause X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt ψ eXt hψ hunitψ jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ hg _hstruct D) :
    IritaniHomogeneityClause X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ hg _hstruct D' := by
  rw [iritaniHomogeneityClause_iff] at h ⊢
  dsimp only at h ⊢
  simp only [LinearMap.isHomogeneous_def, LinearMap.comp_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.proj_apply] at h ⊢
  constructor
  · intro p y hy
    let x : Hℂ[X̃] ⊗[ℂ] 𝔸 := (σ.symm.toLinearEquiv.lTensor Hℂ[X̃]) y
    have hxmem : x ∈ gradedTensorDegreePiece
        (V := fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint (X̃).over)) n)
        (fun w : ℤ => ⨆ q : ZMod 2, grading (w, q)) p := by
      exact gradedTensorDegreePiece_lTensor_mem (V := fun n =>
        Singular.Cohomology ℂ (TopCat.of (ComplexPoint (X̃).over)) n)
        grading σ.symm.toLinearEquiv.toLinearMap hσgi p y hy
    have hσx : (σ.toLinearEquiv.lTensor Hℂ[X̃]) x = y := by
      change (σ.toLinearEquiv.lTensor Hℂ[X̃])
        ((σ.symm.toLinearEquiv.lTensor Hℂ[X̃]) y) = y
      exact LinearEquiv.apply_symm_apply (σ.toLinearEquiv.lTensor Hℂ[X̃]) y
    have hDmem : (D.2.2.1 x).1 ∈ gradedTensorDegreePiece
        (V := fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint X.over)) n)
        (fun w : ℤ => ⨆ q : ZMod 2, grading (w, q)) (p + 0) := by
      exact h.1 p x hxmem
    have hout : (σ.toLinearEquiv.lTensor Hℂ[X]) (D.2.2.1 x).1 ∈ gradedTensorDegreePiece
        (V := fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint X.over)) n)
        (fun w : ℤ => ⨆ q : ZMod 2, grading (w, q)) (p + 0) := by
      exact gradedTensorDegreePiece_lTensor_mem (V := fun n =>
        Singular.Cohomology ℂ (TopCat.of (ComplexPoint X.over)) n)
        grading σ.toLinearEquiv.toLinearMap hσg (p + 0) (D.2.2.1 x).1 hDmem
    change (D'.2.2.1 y).1 ∈ gradedTensorDegreePiece
        (V := fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint X.over)) n)
        (fun w : ℤ => ⨆ q : ZMod 2, grading (w, q)) (p + 0)
    rw [← hσx]
    rw [hΨ x]
    exact hout
  · intro j p y hy
    let x : Hℂ[X̃] ⊗[ℂ] 𝔸 := (σ.symm.toLinearEquiv.lTensor Hℂ[X̃]) y
    have hxmem : x ∈ gradedTensorDegreePiece
        (V := fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint (X̃).over)) n)
        (fun w : ℤ => ⨆ q : ZMod 2, grading (w, q)) p := by
      exact gradedTensorDegreePiece_lTensor_mem (V := fun n =>
        Singular.Cohomology ℂ (TopCat.of (ComplexPoint (X̃).over)) n)
        grading σ.symm.toLinearEquiv.toLinearMap hσgi p y hy
    have hσx : (σ.toLinearEquiv.lTensor Hℂ[X̃]) x = y := by
      change (σ.toLinearEquiv.lTensor Hℂ[X̃])
        ((σ.symm.toLinearEquiv.lTensor Hℂ[X̃]) y) = y
      exact LinearEquiv.apply_symm_apply (σ.toLinearEquiv.lTensor Hℂ[X̃]) y
    have hDmem : (D.2.2.1 x).2 j ∈ gradedTensorDegreePiece
        (V := fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Z.over)) n)
        (fun w : ℤ => ⨆ q : ZMod 2, grading (w, q)) (p + -(r : ℤ)) := by
      exact h.2 j p x hxmem
    have hout : (σ.toLinearEquiv.lTensor Hℂ[Z]) ((D.2.2.1 x).2 j) ∈ gradedTensorDegreePiece
        (V := fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Z.over)) n)
        (fun w : ℤ => ⨆ q : ZMod 2, grading (w, q)) (p + -(r : ℤ)) := by
      exact gradedTensorDegreePiece_lTensor_mem (V := fun n =>
        Singular.Cohomology ℂ (TopCat.of (ComplexPoint Z.over)) n)
        grading σ.toLinearEquiv.toLinearMap hσg (p + -(r : ℤ)) ((D.2.2.1 x).2 j) hDmem
    change (D'.2.2.1 y).2 j ∈ gradedTensorDegreePiece
        (V := fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Z.over)) n)
        (fun w : ℤ => ⨆ q : ZMod 2, grading (w, q)) (p + -(r : ℤ))
    rw [← hσx]
    rw [hΨ x]
    exact hout

end

end HodgeAtoms
