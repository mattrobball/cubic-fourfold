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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.center_transport.parameter
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.api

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

local notation "cn" => masterCenterNormalData X I r hr hcodim

set_option cleanup.letToHave false in
/-- Decomposition data for the standard center give decomposition data for the center `Z` with the
same coordinates. -/
theorem exists_centerTransport_data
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
    (hAZ' : IsAmple cn.1.scheme ((InvertibleSheaf.pullback (cn.2.1.hom ≫ eZ.inv).left).obj AZ))
    (φZ' : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint cn.1.over)) n)))
    (hφZ' : ∀ i, ∃ a, φZ' i = DirectSum.of _ (eC i) a)
    (hunitZ' : φZ' 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint cn.1.over))))
    (hφrel : ∀ i, φZ' i = DirectSum.lmap (fun n => Singular.cohomologyMap ℚ n
      (TopCat.ofHom (Point.continuousMap (cn.2.1.hom ≫ eZ.inv)))) (φZ i))
    (ε : Hℂ[cn.1] ≃ₗ[ℂ] Hℂ[Z])
    (hε : ∀ y, ε.symm y = DirectSum.lmap (fun n => Singular.cohomologyMap ℂ n
      (TopCat.ofHom (Point.continuousMap (cn.2.1.hom ≫ eZ.inv)))) y)
    (sXt : ParameterSubstitutionData X cn.1 I cn.2.1 r hr hcodim g ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt db
        grading 𝒜 F
        (IsLaurentCoefficientMap.ofBlowup AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
          LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt))
    (D : IritaniDecompositionData X cn.1 I cn.2.1 r hr hcodim g ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt ((InvertibleSheaf.pullback (cn.2.1.hom ≫ eZ.inv).left).obj AZ) hAZ' LZ φZ' eC hφZ' hunitZ' jZ hjZ.injective hdZ hg _hstruct) :
    ∃ (sXt' : ParameterSubstitutionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
        grading 𝒜 F
        (IsLaurentCoefficientMap.ofBlowup AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
          LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt))
      (D' : IritaniDecompositionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ hg _hstruct),
      (sXt'.1.1 = sXt.1.1) ∧
      (sXt'.1.2 = sXt.1.2) ∧
      (∀ l, D'.1.1.1 l = D.1.1.1 l) ∧
      (D'.1.1.2 = D.1.1.2) ∧
      (∀ j l, (D'.2.1 j).1.1 l = (D.2.1 j).1.1 l) ∧
      (∀ j, ∀ x y, (D'.2.1 j).1.2 x y = ε.lTensor 𝔸 ((D.2.1 j).1.2 ((ε.lTensor 𝔸).symm x) ((ε.lTensor 𝔸).symm y))) ∧
      (∀ x, D'.2.2.1 x = ((D.2.2.1 x).1, fun j => ε.rTensor 𝔸 ((D.2.2.1 x).2 j))) := by
  let sXt' : ParameterSubstitutionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F
      (IsLaurentCoefficientMap.ofBlowup AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
        LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt) :=
    ⟨sXt.1, by
      obtain ⟨parityPieces, parityDecomposition, pairingExtension, h, v, u', expV, cEval, hadm⟩ := sXt.2
      refine ⟨parityPieces, ?_⟩
      refine ⟨parityDecomposition, ?_⟩
      refine ⟨pairingExtension, ?_⟩
      refine ⟨h, ?_⟩
      refine ⟨v, ?_⟩
      refine ⟨u', ?_⟩
      refine ⟨expV, ?_⟩
      refine ⟨cEval, ?_⟩
      rw [admissibleSubstitution.eq_def] at hadm ⊢
      exact hadm⟩
  let tau' : ParameterSubstitutionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F
      (IsLaurentCoefficientMap.ofX AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
        LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt) :=
    ⟨D.1.1, by
      obtain ⟨parityPieces, parityDecomposition, pairingExtension, h, v, u', expV, cEval, hadm⟩ := D.1.2
      refine ⟨parityPieces, ?_⟩
      refine ⟨parityDecomposition, ?_⟩
      refine ⟨pairingExtension, ?_⟩
      refine ⟨h, ?_⟩
      refine ⟨v, ?_⟩
      refine ⟨u', ?_⟩
      refine ⟨expV, ?_⟩
      refine ⟨cEval, ?_⟩
      rw [admissibleSubstitution.eq_def] at hadm ⊢
      exact hadm⟩
  have hparams : ∀ j : Fin (r - 1),
      ∃ q : ParameterSubstitutionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
        grading 𝒜 F (IsLaurentCoefficientMap.ofCenter AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ),
        (∀ l, q.1.1 l = (D.2.1 j).1.1 l) ∧
        ∀ x y, q.1.2 x y = ε.lTensor 𝔸 ((D.2.1 j).1.2 ((ε.lTensor 𝔸).symm x) ((ε.lTensor 𝔸).symm y)) := by
    intro j
    refine exists_centerTransport_parameter X Z I eZ r hr hcodim g ω N hN
      ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir
      AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt
      AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ _hstruct
      hAZ' φZ' hφZ' hunitZ' hφrel ε hε (D.2.1 j)
  choose q hq hprod using hparams
  let E : ((Hℂ[X] ⊗[ℂ] 𝔸) × (Fin (r - 1) → Hℂ[cn.1] ⊗[ℂ] 𝔸)) ≃ₗ[ℂ]
      ((Hℂ[X] ⊗[ℂ] 𝔸) × (Fin (r - 1) → Hℂ[Z] ⊗[ℂ] 𝔸)) :=
    LinearEquiv.prodCongr (LinearEquiv.refl ℂ (Hℂ[X] ⊗[ℂ] 𝔸))
      (LinearEquiv.piCongrRight (fun _ : Fin (r - 1) => ε.rTensor 𝔸))
  let Psi' : Hℂ[X̃] ⊗[ℂ] 𝔸 ≃ₗ[ℂ]
      (Hℂ[X] ⊗[ℂ] 𝔸) × (Fin (r - 1) → Hℂ[Z] ⊗[ℂ] 𝔸) := D.2.2.1.trans E
  have hε_mul (f : 𝔸) (x : Hℂ[cn.1] ⊗[ℂ] 𝔸) :
      ε.rTensor 𝔸 (LinearMap.lTensor Hℂ[cn.1] (LinearMap.mulLeft ℂ f) x) =
        LinearMap.lTensor Hℂ[Z] (LinearMap.mulLeft ℂ f) (ε.rTensor 𝔸 x) := by
    have h₁ := LinearMap.rTensor_comp_lTensor (R := ℂ) Hℂ[cn.1]
      (N := 𝔸) (P := Hℂ[Z]) (Q := 𝔸) ε.toLinearMap (LinearMap.mulLeft ℂ f)
    have h₂ := LinearMap.lTensor_comp_rTensor (R := ℂ) Hℂ[cn.1]
      (N := 𝔸) (P := Hℂ[Z]) (Q := 𝔸) ε.toLinearMap (LinearMap.mulLeft ℂ f)
    exact (LinearMap.congr_fun h₁ x).trans (LinearMap.congr_fun h₂ x).symm
  have hPsi' : ∀ (f : 𝔸) (y : Hℂ[X̃] ⊗[ℂ] 𝔸),
      Psi' (LinearMap.lTensor _ (LinearMap.mulLeft ℂ f) y) =
        (LinearMap.lTensor _ (LinearMap.mulLeft ℂ f) (Psi' y).1,
          fun j => LinearMap.lTensor _ (LinearMap.mulLeft ℂ f) ((Psi' y).2 j)) := by
    intro f y
    simp only [Psi', LinearEquiv.trans_apply]
    rw [D.2.2.2 f y]
    simp only [E, LinearEquiv.prodCongr_apply, LinearEquiv.piCongrRight_apply,
      LinearEquiv.refl_apply]
    apply Prod.ext
    · rfl
    · funext j
      exact hε_mul f ((D.2.2.1 y).2 j)
  let D' : IritaniDecompositionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ hg _hstruct :=
    (tau', q, ⟨Psi', hPsi'⟩)
  refine ⟨sXt', D', rfl, rfl, ?_, rfl, ?_, ?_, ?_⟩
  · intro l
    rfl
  · exact hq
  · exact hprod
  · intro x
    rfl

end

end HodgeAtoms
