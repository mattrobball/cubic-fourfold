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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.slice_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.canonical_slice_matrices
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_statement.admissible_point
public import HodgeAtoms.Nodes.«def».iritani.kirwan_slice_series
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.decomposition_of_matrices.target_independent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.decomposition_of_matrices.target_monoid_cast
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.decomposition_of_matrices.grading_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.blowup_target_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry

set_option linter.unusedSectionVars false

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


local notation "Center[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "HCat" => fun (U : TopCat) n =>
  U.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n

local notation "HT" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClassT" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))
local notation "KIdx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e
local notation "Zsub[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)

section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] admissibleParameterPullback smoothCenterBlowupVariety
attribute [local irreducible] oneCycleGroup
attribute [local irreducible] equivariantCurveLattice laurentQuantumModules
attribute [local irreducible] blowupTargetCompletion blowupLaurent coneBulkCoefficient

variable (X : SmoothProjectiveComplexVariety)
  (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I)
  (ω : AmpleRealDivisorClass DeformationCenter[X.over,I].blowUp)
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

local notation "cn" => masterCenterNormalData X I r hr hcodim

attribute [local irreducible] AlgCat.instRingObjForgetAlgHomCarrier in
set_option cleanup.letToHave false in
/-- Degree equations for the nonvanishing coefficients of the finite slice matrix `E₀` in the
Kirwan target completion algebra. -/
theorem IsKirwanSliceMatrices.degree_bounds
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hKir : DegenerationHyperplaneClasses gKir)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (HCat (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (HCat (TopCat.of (ComplexPoint Center[X.over,I])) q))
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    [Fintype ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    [LinearOrder ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    (bXt : Module.Basis ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) ℂ
      (OrdinaryCohomologyRing (ComplexPoint (X̃).over) ℂ))
    (τIndex : KIdx(ιX,ιZ,r) ↪ {a : ℕ // 0 < a})
    (U : KIdx(ιX,ιZ,r) → 𝒮((Sum.elim (fun i => (i.1 : ZMod 2)) (fun i => (i.1 : ZMod 2)) :
        KIdx(ιX,ιZ,r) → ZMod 2),(masterEffectiveEnergy X.over I r hr hcodim gKir
        (masterOrdinaryCurveCoord_surjective X.over I r hr hcodim _ gKir) ω),LaurentSeries ℂ))
    (ΨW : Matrix (KIdx(ιX,ιZ,r)) (KIdx(ιX,ιZ,r)) 𝒮((Sum.elim (fun i => (i.1 : ZMod 2)) (fun i => (i.1 : ZMod 2)) :
        KIdx(ιX,ιZ,r) → ZMod 2),(masterEffectiveEnergy X.over I r hr hcodim gKir
        (masterOrdinaryCurveCoord_surjective X.over I r hr hcodim _ gKir) ω),
        LaurentSeries (LaurentPolynomial ℂ)))
    (E₀ E₀' : KIdx(ιX,ιZ,r) → KIdx(ιX,ιZ,r) → coneBulkCompletedAlgebra (blowupTargetCompletion ℂ X.over I r hr hcodim _ gKir ω db).2.2.2)
    (hE : IsCanonicalKirwanSliceMatrices X I r hr hcodim gKir hKir ω bX bZ bXt db τIndex U ΨW E₀ E₀') :
    let tc := blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim _ gKir ω db
    let δ : KIdx(ιX,ιZ,r) → ℕ := Sum.elim (fun a => a.1) (fun a => 2 * a.2.1.val + a.1 + 2)
    (∀ (i : Σ q, ιX q) k (d : tc.1) ν m l,
      (blowupLaurent ℂ (r : ℤ)).presentation.coefficient m l
          (coneBulkCoefficient tc.2.2.2 d ν (E₀ (.inl i) k)) ≠ 0 →
      (tc.2.1 d + l * (if Even (r : ℤ) then -2 else -1)) +
        (ν.1.sum (fun n c => (c : ℤ) * (2 - (db n.val : ℤ))) +
          ∑ n ∈ ν.2, (2 - (db n.val : ℤ))) + 2 * (m : ℤ) = (δ k : ℤ) - i.1 + 0) ∧
    (∀ (j : Fin (r - 1)) (i : Σ q, ιZ q) k (d : tc.1) ν m l,
      (blowupLaurent ℂ (r : ℤ)).presentation.coefficient m l
          (coneBulkCoefficient tc.2.2.2 d ν (E₀ (.inr ⟨i.1, (j, i.2)⟩) k)) ≠ 0 →
      (tc.2.1 d + l * (if Even (r : ℤ) then -2 else -1)) +
        (ν.1.sum (fun n c => (c : ℤ) * (2 - (db n.val : ℤ))) +
          ∑ n ∈ ν.2, (2 - (db n.val : ℤ))) + 2 * (m : ℤ) = (δ k : ℤ) - i.1 + -(r : ℤ)) := by
  intro tc δ
  have hmon := blowupTargetCompletion_monoid (K := ℂ) ℂ X.over I r hr hcodim _ gKir ω db
  refine ⟨fun i k d ν m l hne => ?_, fun j i k d ν m l hne => ?_⟩
  · let d' : (equivariantCurveLattice ℂ X.over I r hr hcodim _ gKir).2.1.1 :=
      ⟨d.1, hmon ▸ d.2⟩
    have hcast := blowupTargetCompletion_coneBulkCoefficient_eq_of_val_eq (K := ℂ) ℂ X.over I r hr hcodim _ gKir ω db d d' rfl ν (E₀ (.inl i) k)
    have hne' := ne_of_eq_of_ne (congrArg ((blowupLaurent ℂ (r : ℤ)).presentation.coefficient m l) hcast.symm) hne
    have hh := hE.degree_base k d' ν m l i hne'
    rw [blowupTargetCompletion_deg_apply]
    rcases k with k | ⟨q, l', k⟩
    · have hh' := hh; dsimp only [d'] at hh'; simp only [δ, Sum.elim_inl]; linarith
    · have hh' := hh; dsimp only [d'] at hh'; simp only [δ, Sum.elim_inr]; linarith
  · let d' : (equivariantCurveLattice ℂ X.over I r hr hcodim _ gKir).2.1.1 :=
      ⟨d.1, hmon ▸ d.2⟩
    have hcast := blowupTargetCompletion_coneBulkCoefficient_eq_of_val_eq (K := ℂ) ℂ X.over I r hr hcodim _ gKir ω db d d' rfl ν (E₀ (.inr ⟨i.1, (j, i.2)⟩) k)
    have hne' := ne_of_eq_of_ne (congrArg ((blowupLaurent ℂ (r : ℤ)).presentation.coefficient m l) hcast.symm) hne
    have hh := hE.degree_center k j d' ν m l i hne'
    rw [blowupTargetCompletion_deg_apply]
    rcases k with k | ⟨q, l', k⟩
    · have hh' := hh; dsimp only [d'] at hh'; simp only [δ, Sum.elim_inl]; linarith
    · have hh' := hh; dsimp only [d'] at hh'; simp only [δ, Sum.elim_inr]; linarith

set_option cleanup.letToHave false in
/-- The rows of the base of the finite slice matrix, read in the coefficient algebra of the
decomposition, have degree `0`, and the rows of the center have degree `-r`. -/
theorem IsKirwanSliceMatrices.entry_degrees
    (grading : ℤ × ZMod 2 → Submodule ℂ 𝔸) [GradedRing grading]
    [SupercommutativeAlgebra 𝔸 grading]
    (𝒜 : ZMod 2 → Submodule ℂ 𝔸) [GradedAlgebra 𝒜]
    (F : ℕ → Ideal 𝔸)
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hKir : DegenerationHyperplaneClasses gKir)
    (hstruct : IsActualConeBulkStructure (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω db).2.2.2
      (((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B)) (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)))) grading 𝒜 F)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (HCat (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (HCat (TopCat.of (ComplexPoint Center[X.over,I])) q))
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    [Fintype ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    [LinearOrder ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    (bXt : Module.Basis ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) ℂ
      (OrdinaryCohomologyRing (ComplexPoint (X̃).over) ℂ))
    (τIndex : KIdx(ιX,ιZ,r) ↪ {a : ℕ // 0 < a})
    (U : KIdx(ιX,ιZ,r) → 𝒮((Sum.elim (fun i => (i.1 : ZMod 2)) (fun i => (i.1 : ZMod 2)) :
        KIdx(ιX,ιZ,r) → ZMod 2),(masterEffectiveEnergy X.over I r hr hcodim gKir
        (masterOrdinaryCurveCoord_surjective X.over I r hr hcodim _ gKir) ω),LaurentSeries ℂ))
    (ΨW : Matrix (KIdx(ιX,ιZ,r)) (KIdx(ιX,ιZ,r)) 𝒮((Sum.elim (fun i => (i.1 : ZMod 2)) (fun i => (i.1 : ZMod 2)) :
        KIdx(ιX,ιZ,r) → ZMod 2),(masterEffectiveEnergy X.over I r hr hcodim gKir
        (masterOrdinaryCurveCoord_surjective X.over I r hr hcodim _ gKir) ω),
        LaurentSeries (LaurentPolynomial ℂ)))
    (E₀ E₀' : KIdx(ιX,ιZ,r) → KIdx(ιX,ιZ,r) → coneBulkCompletedAlgebra (blowupTargetCompletion ℂ X.over I r hr hcodim _ gKir ω db).2.2.2)
    (hE : IsCanonicalKirwanSliceMatrices X I r hr hcodim gKir hKir ω bX bZ bXt db τIndex U ΨW E₀ E₀')
    (h : 𝔸 = coneBulkCompletedAlgebra
      (blowupTargetCompletion ℂ X.over I r hr hcodim _ gKir ω db).2.2.2)
    (E : KIdx(ιX,ιZ,r) → KIdx(ιX,ιZ,r) → 𝔸)
    (hEE : ∀ i j, (eqToIso h).toAlgEquiv (E i j) = E₀ i j) :
    let δ : KIdx(ιX,ιZ,r) → ℕ := Sum.elim (fun a => a.1) (fun a => 2 * a.2.1.val + a.1 + 2)
    (∀ (i : Σ q, ιX q) k, E (.inl i) k ∈ ⨆ p : ZMod 2, grading ((δ k : ℤ) - i.1 + 0, p)) ∧
    ∀ (j : Fin (r - 1)) (i : Σ q, ιZ q) k, E (.inr ⟨i.1, (j, i.2)⟩) k ∈
      ⨆ p : ZMod 2, grading ((δ k : ℤ) - i.1 + -(r : ℤ), p) := by
  intro δ
  have hind := blowupTargetCompletion_independent X I r hr hcodim g gKir ω db
  have hA := blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db
  have hB := IsKirwanSliceMatrices.degree_bounds X I r hr hcodim ω db
    gKir hKir bX bZ bXt τIndex U ΨW E₀ E₀' hE
  refine ⟨fun i k => mem_iSup_grading_of_equal_package (r : ℤ) _ _ hind 𝔸 hA h grading 𝒜 F hstruct
      _ _ _ (hEE (.inl i) k) (hB.1 i k),
    fun j i k => mem_iSup_grading_of_equal_package (r : ℤ) _ _ hind 𝔸 hA h grading 𝒜 F hstruct
      _ _ _ (hEE (.inr ⟨i.1, (j, i.2)⟩) k) (hB.2 j i k)⟩

end

end HodgeAtoms
