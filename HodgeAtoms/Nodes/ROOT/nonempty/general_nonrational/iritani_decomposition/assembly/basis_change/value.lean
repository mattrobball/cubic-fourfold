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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution.api.bulk_linear_substitution_apply_of_mem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations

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
/-- A reconstructed solution with values in one rational basis of the blowup has values in the
other basis after the linear change of the bulk coordinates. -/
theorem kirwanReconstruction_isValue_transport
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
    (τA : TopologicalSpace 𝔸) (z a : 𝔸)
    (Q : (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.1 → 𝔸)
    (b : {k : ℕ // 0 < k} → 𝔸)
    (hpres : CenterLaurentOperatorsPresented X Z I eZ r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω N hN AZ hAZ LZ φZ eC hφZ hunitZ
      db jZ hjZ.injective hdZ ℓX hℓX ℓXt hℓXt τA z a Q b)
    (ops : @LaurentConeBulkOperators 𝔸 _ _ τA _ _ db z a Q b)
    (hb : ∀ k, b k ∈ grading (2 - (db k : ℤ), (db k : ZMod 2)))
    (_hstruct : IsActualConeBulkStructure (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω db).2.2.2
      (((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B)) (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)))) grading 𝒜 F)
    (ψ : Module.Basis (Fin (LXt + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint (X̃).over)) n)))
    (hψ : ∀ i, ∃ a, ψ i = DirectSum.of _ (eXt i) a)
    (hunitψ : ψ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint (X̃).over))))
    (M : Matrix (Fin (LXt + 1)) (Fin (LXt + 1)) ℂ)
    (hM : ∀ α, (quantumPoincareBasis (X̃) ψ).1 α =
      ∑ β, M β α • (quantumPoincareBasis (X̃) φXt).1 β)
    (P : Matrix (Fin (LXt + 1)) (Fin (LXt + 1)) ℂ)
    (hMP : M * P = 1) (hPM : P * M = 1)
    (D : IritaniDecompositionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt ψ eXt hψ hunitψ jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ hg _hstruct)
    (D' : IritaniDecompositionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ hg _hstruct)
    (σ : 𝔸 ≃ₐ[ℂ] 𝔸)
    (hτ : ∀ l, D'.1.1.1 l = σ (D.1.1.1 l))
    (hς : ∀ j l, (D'.2.1 j).1.1 l = σ ((D.2.1 j).1.1 l))
    (hΨ : ∀ x, D'.2.2.1 (σ.toLinearEquiv.lTensor Hℂ[X̃] x) =
      (σ.toLinearEquiv.lTensor Hℂ[X] (D.2.2.1 x).1,
        fun j => σ.toLinearEquiv.lTensor Hℂ[Z] ((D.2.2.1 x).2 j)))
    (hσf : @IsBulkFreeSubstitution 𝔸 _ _ τA _ _ db z a Q b ops σ.toAlgHom (bulkLinearSubstitution b jXt P))
    (h : (∃ R : KirwanReconstruction X I r hr hcodim gKir hKir ω,
        R.IsValue X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir hg AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX LXt ψ eXt hψ hunitψ jXt hjXt hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ τA z a Q b hpres ops hb _hstruct D)) :
    (∃ R : KirwanReconstruction X I r hr hcodim gKir hKir ω,
        R.IsValue X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir hg AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ τA z a Q b hpres ops hb _hstruct D') := by
  obtain ⟨R, h⟩ := h
  obtain ⟨curveMem, t, E, htD, hED, hτD, hςD, hΨD⟩ := h.exists_values
  have hσsum : ∀ {κ : Type} (f : κ → 𝔸) (s : Finset κ), σ (∑ x ∈ s, f x) = ∑ x ∈ s, σ (f x) :=
    fun f s => map_sum σ f s
  have hσsmul : ∀ (c : ℂ) (x : 𝔸), σ (c • x) = c • σ x := by
    intro c x
    rw [Algebra.smul_def, map_mul, AlgEquiv.commutes, Algebra.smul_def]
  have hid : ∀ θ j, ∑ α, R.basis.repr (complexBettiToTauCeti (TopCat.of (ComplexPoint (X̃).over))
        ((quantumPoincareBasis X̃ ψ).1 α)) j * P α θ =
      R.basis.repr (complexBettiToTauCeti (TopCat.of (ComplexPoint (X̃).over))
        ((quantumPoincareBasis X̃ φXt).1 θ)) j := by
    intro θ j
    have hb : ∀ α, R.basis.repr (complexBettiToTauCeti (TopCat.of (ComplexPoint (X̃).over))
        ((quantumPoincareBasis X̃ ψ).1 α)) j =
        ∑ β, M β α * R.basis.repr (complexBettiToTauCeti (TopCat.of (ComplexPoint (X̃).over))
          ((quantumPoincareBasis X̃ φXt).1 β)) j := by
      intro α
      have e := congrArg (fun v => R.basis.repr (complexBettiToTauCeti
        (TopCat.of (ComplexPoint (X̃).over)) v) j) (hM α)
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply] at e
      exact e
    calc ∑ α, R.basis.repr (complexBettiToTauCeti (TopCat.of (ComplexPoint (X̃).over))
          ((quantumPoincareBasis X̃ ψ).1 α)) j * P α θ
        = ∑ α, (∑ β, M β α * R.basis.repr (complexBettiToTauCeti
            (TopCat.of (ComplexPoint (X̃).over))
            ((quantumPoincareBasis X̃ φXt).1 β)) j) * P α θ :=
          Finset.sum_congr rfl fun α _ => by rw [hb α]
      _ = ∑ α, ∑ β, M β α * R.basis.repr (complexBettiToTauCeti
            (TopCat.of (ComplexPoint (X̃).over))
            ((quantumPoincareBasis X̃ φXt).1 β)) j * P α θ := by
          simp only [Finset.sum_mul]
      _ = ∑ β, ∑ α, M β α * R.basis.repr (complexBettiToTauCeti
            (TopCat.of (ComplexPoint (X̃).over))
            ((quantumPoincareBasis X̃ φXt).1 β)) j * P α θ := Finset.sum_comm
      _ = ∑ β, (M * P) β θ * R.basis.repr (complexBettiToTauCeti
            (TopCat.of (ComplexPoint (X̃).over))
            ((quantumPoincareBasis X̃ φXt).1 β)) j := by
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [Matrix.mul_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ => mul_right_comm _ _ _
      _ = ∑ β, (if β = θ then (1 : ℂ) else 0) * R.basis.repr (complexBettiToTauCeti
            (TopCat.of (ComplexPoint (X̃).over))
            ((quantumPoincareBasis X̃ φXt).1 β)) j := by
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [hMP]
          rfl
      _ = R.basis.repr (complexBettiToTauCeti (TopCat.of (ComplexPoint (X̃).over))
            ((quantumPoincareBasis X̃ φXt).1 θ)) j := by
          rw [Finset.sum_eq_single θ]
          · simp
          · intro β _ hβ
            simp [hβ]
          · intro h
            exact absurd (Finset.mem_univ θ) h
  have key : ∀ j, σ (∑ α, R.basis.repr (complexBettiToTauCeti (TopCat.of (ComplexPoint (X̃).over))
        ((quantumPoincareBasis X̃ ψ).1 α)) j • b (jXt α)) =
      ∑ α, R.basis.repr (complexBettiToTauCeti (TopCat.of (ComplexPoint (X̃).over))
        ((quantumPoincareBasis X̃ φXt).1 α)) j • b (jXt α) := by
    intro j
    calc σ (∑ α, R.basis.repr (complexBettiToTauCeti (TopCat.of (ComplexPoint (X̃).over))
            ((quantumPoincareBasis X̃ ψ).1 α)) j • b (jXt α))
        = ∑ α, σ (R.basis.repr (complexBettiToTauCeti (TopCat.of (ComplexPoint (X̃).over))
            ((quantumPoincareBasis X̃ ψ).1 α)) j • b (jXt α)) := hσsum _ _
      _ = ∑ α, R.basis.repr (complexBettiToTauCeti (TopCat.of (ComplexPoint (X̃).over))
            ((quantumPoincareBasis X̃ ψ).1 α)) j • σ (b (jXt α)) :=
          Finset.sum_congr rfl fun α _ => hσsmul _ _
      _ = ∑ α, R.basis.repr (complexBettiToTauCeti (TopCat.of (ComplexPoint (X̃).over))
            ((quantumPoincareBasis X̃ ψ).1 α)) j •
            bulkLinearSubstitution b jXt P (jXt α) := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [show σ (b (jXt α)) = bulkLinearSubstitution b jXt P (jXt α) from
            hσf.1.2.2.2.2 (jXt α)]
      _ = ∑ α, R.basis.repr (complexBettiToTauCeti (TopCat.of (ComplexPoint (X̃).over))
            ((quantumPoincareBasis X̃ ψ).1 α)) j •
            ∑ θ, P α θ • b (jXt θ) := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [bulkLinearSubstitution_apply_of_mem b jXt P hjXt.injective α]
      _ = ∑ α, ∑ θ, (R.basis.repr (complexBettiToTauCeti (TopCat.of (ComplexPoint (X̃).over))
            ((quantumPoincareBasis X̃ ψ).1 α)) j * P α θ) • b (jXt θ) := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun θ _ => ?_
          rw [smul_smul]
      _ = ∑ θ, (∑ α, R.basis.repr (complexBettiToTauCeti (TopCat.of (ComplexPoint (X̃).over))
            ((quantumPoincareBasis X̃ ψ).1 α)) j * P α θ) • b (jXt θ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun θ _ => ?_
          rw [← Finset.sum_smul]
      _ = ∑ α, R.basis.repr (complexBettiToTauCeti (TopCat.of (ComplexPoint (X̃).over))
            ((quantumPoincareBasis X̃ φXt).1 α)) j • b (jXt α) := by
          refine Finset.sum_congr rfl fun θ _ => ?_
          rw [hid θ j]
  have hβfun : (fun j => ∑ α, R.basis.repr (complexBettiToTauCeti (TopCat.of (ComplexPoint (X̃).over))
        ((quantumPoincareBasis X̃ φXt).1 α)) j • b (jXt α)) =
      fun j => σ (∑ α, R.basis.repr (complexBettiToTauCeti (TopCat.of (ComplexPoint (X̃).over))
        ((quantumPoincareBasis X̃ ψ).1 α)) j • b (jXt α)) := funext fun j => (key j).symm
  refine ⟨R, curveMem, fun i => σ (t i), fun i j => σ (E i j), ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only []
    rw [hβfun]
    exact IsBulkSeriesValue.map (htD i) hσf hσf.1.1
  · intro i j
    dsimp only []
    rw [hβfun]
    exact IsBulkSeriesValue.map (hED i j) hσf hσf.1.1
  · intro i
    dsimp only []
    rw [hτ i, hτD i, hσsum]
    exact Finset.sum_congr rfl fun s _ => hσsmul _ _
  · intro j i
    dsimp only []
    rw [hς j i, hςD j i, hσsum]
    exact Finset.sum_congr rfl fun s _ => hσsmul _ _
  · intro a
    dsimp only []
    have hstep : σ.toLinearEquiv.lTensor Hℂ[X̃]
        ((complexBettiToTauCeti (TopCat.of (ComplexPoint (X̃).over))).symm (R.basis a) ⊗ₜ[ℂ]
          (1 : 𝔸)) =
        (complexBettiToTauCeti (TopCat.of (ComplexPoint (X̃).over))).symm (R.basis a) ⊗ₜ[ℂ]
          (1 : 𝔸) := by
      rw [LinearEquiv.lTensor_tmul]
      exact congrArg
        (fun x => (complexBettiToTauCeti (TopCat.of (ComplexPoint (X̃).over))).symm (R.basis a) ⊗ₜ[ℂ]
          x) (map_one σ)
    have hΨD' : D.2.2.1
        ((complexBettiToTauCeti (TopCat.of (ComplexPoint (X̃).over))).symm (R.basis a) ⊗ₜ[ℂ]
          (1 : 𝔸)) = _ := hΨD a
    rw [← hstep, hΨ _, hΨD']
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · rw [map_sum]
      refine Finset.sum_congr rfl fun s _ => rfl
    · funext j
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ => rfl

end

end HodgeAtoms
