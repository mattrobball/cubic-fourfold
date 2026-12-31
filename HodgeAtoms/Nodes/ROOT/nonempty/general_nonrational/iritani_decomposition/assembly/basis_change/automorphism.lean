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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.center_laurent_operators_presented
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkZeroRestriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.bulk_linear_automorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.target.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.basis_change.automorphism_weight_pos
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.blowup_target_completion_wt_facts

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


section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] admissibleParameterPullback smoothCenterBlowupVariety
attribute [local irreducible] oneCycleGroup
attribute [local irreducible] equivariantCurveLattice laurentQuantumModules
attribute [local irreducible] blowupLaurent degreewiseBulkCoordinateCompletion
attribute [local irreducible] AlgCat.instRingObjForgetAlgHomCarrier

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
local notation "Tgt" => (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) g ω db)
local notation "Laur" => blowupLaurent ℂ (r : ℤ)

set_option cleanup.letToHave false in
/-- The linear change of the bulk coordinates by an invertible matrix that respects degrees extends
to an automorphism of the coefficient algebra that keeps all of its structure. -/
theorem exists_basisChange_automorphism
    (grading : ℤ × ZMod 2 → Submodule ℂ 𝔸) [GradedRing grading]
    [SupercommutativeAlgebra 𝔸 grading]
    (𝒜 : ZMod 2 → Submodule ℂ 𝔸) [GradedAlgebra 𝒜]
    (F : ℕ → Ideal 𝔸)
    (LXt : ℕ) (eXt : Fin (LXt + 1) → ℕ) (jXt : Fin (LXt + 1) → {a : ℕ // 0 < a}) (hjXt : StrictMono jXt)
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
    (_hstruct : IsActualConeBulkStructure (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω db).2.2.2
      (((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B)) (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)))) grading 𝒜 F)
    (M : Matrix (Fin (LXt + 1)) (Fin (LXt + 1)) ℂ)
    (P : Matrix (Fin (LXt + 1)) (Fin (LXt + 1)) ℂ)
    (hMP : M * P = 1) (hPM : P * M = 1)
    (hPd : ∀ β α, P β α ≠ 0 → eXt β = eXt α) (hMd : ∀ β α, M β α ≠ 0 → eXt β = eXt α) :
    ∃ σ : 𝔸 ≃ₐ[ℂ] 𝔸,
      (@IsBulkFreeSubstitution 𝔸 _ _ τA _ _ db z a Q b ops σ.toAlgHom (bulkLinearSubstitution b jXt P)) ∧
      (∀ w p x, x ∈ grading (w, p) → σ x ∈ grading (w, p)) ∧
      (∀ w p x, x ∈ grading (w, p) → σ.symm x ∈ grading (w, p)) ∧
      (∀ p x, x ∈ 𝒜 p → σ x ∈ 𝒜 p) ∧
      (∀ p x, x ∈ 𝒜 p → σ.symm x ∈ 𝒜 p) ∧
      (∀ n, ∃ m, ∀ x ∈ F m, σ x ∈ F n) ∧
      (letI : CommRing (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.1
      letI : Algebra ℂ (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.2.1
      ∀ (S₀ : Submodule ℂ (blowupLaurent ℂ (r : ℤ)).1) x,
      IsConeBulkCoefficientLimit (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω db).2.2.2 ((eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)).toAlgEquiv) S₀ x →
      IsConeBulkCoefficientLimit (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω db).2.2.2 ((eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)).toAlgEquiv) S₀ (σ x)) ∧
      (letI : CommRing (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.1
      letI : Algebra ℂ (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.2.1
      ∀ x, coneBulkZeroRestriction (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω db).2.2.2 (((eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)).toAlgEquiv) (σ x)) =
      coneBulkZeroRestriction (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω db).2.2.2 (((eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)).toAlgEquiv) x)) ∧
      (∀ α x, ops.bulkDerivative (jXt α) (σ x) =
      σ (∑ β, P β α • ops.bulkDerivative (jXt β) x)) ∧
      (∀ χ w x, ops.curveDerivation χ w (σ x) = σ (ops.curveDerivation χ w x)) ∧
      (∀ x, ops.zEuler (σ x) = σ (ops.zEuler x)) ∧
      (letI : CommRing (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.1
      letI : Algebra ℂ (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.2.1
      ∀ x, (∀ c mb, mb ≠ (0, ∅) →
      coneBulkCoefficient (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω db).2.2.2 c mb (((eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)).toAlgEquiv) x) = 0) → σ x = x) ∧
      (letI : CommRing (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.1
      letI : Algebra ℂ (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.2.1
      ∀ (f : (blowupLaurent ℂ (r : ℤ)).1 →ₗ[ℂ] ℂ) c mb x,
      (∀ mb', f (coneBulkCoefficient (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω db).2.2.2 c mb' (((eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)).toAlgEquiv) x)) = 0) →
      f (coneBulkCoefficient (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω db).2.2.2 c mb (((eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)).toAlgEquiv) (σ x))) = 0) := by
  have hdegA : (if Even (r : ℤ) then (-2 : ℤ) else -1) < 0 := by
    split_ifs <;> decide
  have hfacts := blowupTargetCompletion_wt_facts X Z I eZ r hr hcodim g ω N hN
    ℓX hℓX ℓXt hℓXt db AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ
    τA z a Q b hpres
  dsimp only at hfacts
  refine And.elim (fun hwt hc => ?_) hfacts
  letI : CommRing Laur.1 := Laur.2.1
  letI : Algebra ℂ Laur.1 := Laur.2.2.1
  have hPdeg : ∀ β α, P β α ≠ 0 → db (jXt β) = db (jXt α) := by
    intro β α h
    rw [hdegreeXt β, hdegreeXt α]
    exact hPd β α h
  have hMdeg : ∀ β α, M β α ≠ 0 → db (jXt β) = db (jXt α) := by
    intro β α h
    rw [hdegreeXt β, hdegreeXt α]
    exact hMd β α h
  have hraw := exists_bulkLinear_automorphism
    (C := Tgt.1) (d := db) (L := LXt) (A := 𝔸)
    (j := jXt) (hj := hjXt.injective) (M := P) (N := M)
    (degA := if Even (r : ℤ) then (-2 : ℤ) else -1) (hdegA := hdegA)
    (laur := Laur) (degC := Tgt.2.1) (wt := Tgt.2.2.1) (data := Tgt.2.2.2)
    (hA := blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)
    (τ := τA) (z := z) (a := a) (Q := Q) (b := b)
    (hc := hc) (ops := ops) (hwt := hwt) (grading := grading) (𝒜 := 𝒜) (F := F)
    (hs := _hstruct) (hM := hPdeg) (hN := hMdeg) (hMN := hPM) (hNM := hMP)
  refine Exists.elim hraw (fun σ h => ?_)
  refine And.elim (fun _hcont h => ?_) h
  refine And.elim (fun _hcontSymm h => ?_) h
  refine And.elim (fun hsub h => ?_) h
  refine And.elim (fun _hsubSymm h => ?_) h
  refine And.elim (fun hforward h => ?_) h
  refine And.elim (fun hgrad hforward => ?_) hforward
  refine And.elim (fun hparity hfilt => ?_) hforward
  refine And.elim (fun hbackward h => ?_) h
  refine And.elim (fun hgradSymm hbackward => ?_) hbackward
  refine And.elim (fun hparitySymm _hfiltSymm => ?_) hbackward
  refine And.elim (fun hlim h => ?_) h
  refine And.elim (fun hzero h => ?_) h
  refine And.elim (fun hbulk h => ?_) h
  refine And.elim (fun hcurve h => ?_) h
  refine And.elim (fun heuler h => ?_) h
  refine And.elim (fun hfixed hcoeff => ?_) h
  dsimp only [coneBulkCompletedAlgebra]
  refine ⟨σ, hsub, hgrad, hgradSymm, hparity, hparitySymm, hfilt,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hlim
  · intro x
    convert hzero x using 1
  · exact hbulk
  · exact hcurve
  · exact heuler
  · intro x hx
    apply hfixed x
    convert hx using 1
  · intro f c mb x hx
    convert hcoeff f c mb x (by convert hx using 1) using 1

end

end HodgeAtoms
