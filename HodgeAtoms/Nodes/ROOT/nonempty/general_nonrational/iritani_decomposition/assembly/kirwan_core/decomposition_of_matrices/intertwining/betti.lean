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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.slice_matrices
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_statement.admissible_point
public import HodgeAtoms.Nodes.«def».iritani.kirwan_slice_series
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.actual_pullback_intertwining_along
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.actual_pullback_intertwining.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.decomposition_of_matrices.intertwining.vectors
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_weights.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.bulk_projections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.iritani_blowup_initial_classes_exists

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.decomposition_of_matrices.congr_bases

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry

namespace HodgeAtoms

/-- Changing both the bases and matrix rows by equality preserves the pullback law. -/
theorem finiteSlicePullbackIntertwining_congr_rows
    {A HT HX HC K IX IZ Jc Dir Ξ : Type}
    [Ring A] [Algebra ℂ A]
    [AddCommGroup HT] [Module ℂ HT]
    [AddCommGroup HX] [Module ℂ HX]
    [AddCommGroup HC] [Module ℂ HC]
    [Fintype K] [Fintype IX] [Fintype IZ]
    {bT bT' : K → HT} {bX bX' : IX → HX} {bZ bZ' : IZ → HC}
    {ψB ψB' : IX → K → A} {ψC ψC' : Jc → IZ → K → A}
    {dT : Dir → HT ⊗[ℂ] A → HT ⊗[ℂ] A}
    {qT : Ξ → HT ⊗[ℂ] A → HT ⊗[ℂ] A}
    {zT : HT ⊗[ℂ] A → HT ⊗[ℂ] A}
    {dX : Dir → HX ⊗[ℂ] A → HX ⊗[ℂ] A}
    {qX : Ξ → HX ⊗[ℂ] A → HX ⊗[ℂ] A}
    {zX : HX ⊗[ℂ] A → HX ⊗[ℂ] A}
    {dZ : Jc → Dir → HC ⊗[ℂ] A → HC ⊗[ℂ] A}
    {qZ : Jc → Ξ → HC ⊗[ℂ] A → HC ⊗[ℂ] A}
    {zZ : Jc → HC ⊗[ℂ] A → HC ⊗[ℂ] A}
    (h : finiteSlicePullbackIntertwining bT bX bZ ψB ψC dT qT zT dX qX zX dZ qZ zZ)
    (hT : bT' = bT) (hX : bX' = bX) (hZ : bZ' = bZ)
    (hB : ψB' = ψB) (hC : ψC' = ψC) :
    finiteSlicePullbackIntertwining bT' bX' bZ' ψB' ψC' dT qT zT dX qX zX dZ qZ zZ := by
  subst hB hC
  exact finiteSlicePullbackIntertwining_congr_bases hT.symm hX.symm hZ.symm h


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

attribute [local irreducible] masterCenterNormalData CenterLaurentOperatorsPresented
attribute [local irreducible] blowupLaurent coneBulkCoefficient degreewiseBulkCoordinateCompletion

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

set_option cleanup.letToHave false in
/-- Specialize the actual connection law across an equivalence preserving the
Laurent generators and operators, using the Betti comparison for all three bases. -/
theorem actualPullbackIntertwining_betti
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
    (AZ : InvertibleSheaf cn.1.scheme) (hAZ : IsAmple cn.1.scheme AZ)
    (LZ : ℕ) (φZ : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint cn.1.over)) n)))
    (eC : Fin (LZ + 1) → ℕ) (hφZ : ∀ i, ∃ a, φZ i = DirectSum.of _ (eC i) a)
    (hunitZ : φZ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint cn.1.over))))
    (jZ : Fin (LZ + 1) → {a : ℕ // 0 < a}) (hjZ : StrictMono jZ)
    (hdZ : ∀ i, db (jZ i) = eC i)
    (τA : TopologicalSpace 𝔸) (z a : 𝔸)
    (Q : (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.1 → 𝔸)
    (b : {k : ℕ // 0 < k} → 𝔸)
    (hpres : CenterLaurentOperatorsPresented X cn.1 I cn.2.1 r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ AZ hAZ LZ φZ eC hφZ hunitZ
      db jZ hjZ.injective hdZ ℓX hℓX ℓXt hℓXt τA z a Q b)
    (ops : @LaurentConeBulkOperators 𝔸 _ _ τA _ _ db z a Q b)
    (hb : ∀ k, b k ∈ grading (2 - (db k : ℤ), (db k : ZMod 2)))
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (HCat (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (HCat (TopCat.of (ComplexPoint Center[X.over,I])) q))
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    [Fintype ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    [LinearOrder ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    (bXt : Module.Basis ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) ℂ
      (OrdinaryCohomologyRing (ComplexPoint (X̃).over) ℂ))
    (τIndex : KIdx(ιX,ιZ,r) ↪ {a : ℕ // 0 < a})
    (R : AlgCat.{0} ℂ) [TopologicalSpace R] (zK aK : R)
    (QK : (equivariantCurveLattice ℂ X.over I r hr hcodim _ gKir).2.1.1 → R)
    (bK : {k : ℕ // 0 < k} → R)
    (opsK : LaurentConeBulkOperators R (equivariantCurveLattice ℂ X.over I r hr hcodim _ gKir).2.1.1
      db zK aK QK bK)
    (h : 𝔸 = R)
    (E : KIdx(ιX,ιZ,r) → KIdx(ιX,ιZ,r) → 𝔸)
    (t : KIdx(ιX,ιZ,r) → 𝔸)
    (E₀ : KIdx(ιX,ιZ,r) → KIdx(ιX,ιZ,r) → R)
    (hE : ∀ i j, (eqToIso h).toAlgEquiv (E i j) = E₀ i j)
    (ha : finiteSliceActualPullbackIntertwiningAlong (fun _ _ e => (eqToIso e).toAlgEquiv) X I r hr hcodim gKir hKir bX bZ τIndex db ω bXt
      R zK aK QK bK opsK (fun i k => E₀ (.inl i) k)
      (fun j i k => E₀ (.inr ⟨i.1, j, i.2⟩) k)
      (fun i => (eqToIso h).toAlgEquiv (t (.inl i))) (fun j i => (eqToIso h).toAlgEquiv (t (.inr ⟨i.1,j,i.2⟩))))
    (hK :
      letI : TopologicalSpace 𝔸 := τA
      let e := (eqToIso h).toAlgEquiv
      let D := (equivariantCurveLattice ℂ X.over I r hr hcodim _ gKir).2.1.1
      let C := (equivariantCurveLattice ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g).2.1.1
      Continuous e ∧ e z = zK ∧ e a = aK ∧
      (∀ (c : C) (c' : D), c.val = c'.val → e (Q c) = QK c') ∧
      (∀ k, e (b k) = bK k) ∧
      (∀ k x, e (ops.bulkDerivative k x) = opsK.bulkDerivative k (e x)) ∧
      (∀ (χ : ((oneCycleGroup X.over.left ⧸
        (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
          (Fin 3 → ℤ)) →+ ℂ) w x, e (ops.curveDerivation (χ.comp C.subtype) w x) =
        opsK.curveDerivation (χ.comp D.subtype) w (e x)) ∧
      (∀ x, e (ops.parity x) = opsK.parity (e x)) ∧
      (∀ x, e (ops.reflect x) = opsK.reflect (e x)) ∧
      ∀ x, e (ops.zEuler x) = opsK.zEuler (e x))
    (pXt : ParameterSubstitutionData X cn.1 I cn.2.1 r hr hcodim g ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt db
        grading 𝒜 F
        (IsLaurentCoefficientMap.ofBlowup AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
          LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt))
    (pX : ParameterSubstitutionData X cn.1 I cn.2.1 r hr hcodim g ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt db
        grading 𝒜 F
        (IsLaurentCoefficientMap.ofX AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
          LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt))
    (pZ : Fin (r - 1) → ParameterSubstitutionData X cn.1 I cn.2.1 r hr hcodim g ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt db
        grading 𝒜 F
        (IsLaurentCoefficientMap.ofCenter AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ))
    (hpXt : ∑ l, (quantumPoincareBasis (X̃) φXt).1 l ⊗ₜ[ℂ] pXt.1.1 l =
      ∑ α, (complexBettiToTauCeti (TopCat.of (ComplexPoint (X̃).over))).symm (bXt α) ⊗ₜ[ℂ] b (τIndex α))
    (hpX : ∑ l, (quantumPoincareBasis X φX).1 l ⊗ₜ[ℂ] pX.1.1 l =
      ∑ s : (Σ q, ιX q), (complexBettiToTauCeti (TopCat.of (ComplexPoint X.over))).symm
        (DirectSum.of _ s.1 (bX s.1 s.2)) ⊗ₜ[ℂ] t (.inl s))
    (hpZ : ∀ j, ∑ l, (quantumPoincareBasis cn.1 φZ).1 l ⊗ₜ[ℂ] (pZ j).1.1 l =
      ∑ s : (Σ q, ιZ q), (complexBettiToTauCeti (TopCat.of (ComplexPoint cn.1.over))).symm
        (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
          (DirectSum.of (fun q => HT (TopCat.of (ComplexPoint Zsub[X.over,I])) q) s.1
            (bZ s.1 s.2))) ⊗ₜ[ℂ] t (.inr ⟨s.1, j, s.2⟩)) :
    letI : TopologicalSpace 𝔸 := τA
    let P := admissibleParameterPullback X cn.1 I cn.2.1 r hr hcodim g ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩
      ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ τA z a Q b hpres ops hb
    finiteSlicePullbackIntertwining (fun α => (complexBettiToTauCeti (TopCat.of (ComplexPoint (X̃).over))).symm (bXt α))
      (fun s : (Σ q, ιX q) => (complexBettiToTauCeti (TopCat.of (ComplexPoint X.over))).symm
        (DirectSum.of _ s.1 (bX s.1 s.2)))
      (fun s : (Σ q, ιZ q) => (complexBettiToTauCeti (TopCat.of (ComplexPoint cn.1.over))).symm
        (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
          (DirectSum.of (fun q => HT (TopCat.of (ComplexPoint Zsub[X.over,I])) q) s.1
            (bZ s.1 s.2))))
      (fun i k => E (.inl i) k) (fun (j : Fin (r - 1)) i k => E (.inr ⟨i.1, (j, i.2)⟩) k)
      (fun α => (P.2.1 pXt).1 (τIndex α)) (P.2.1 pXt).2
      (iritaniZConnection (X̃) φXt eXt 𝔸 db ops pXt.1.1 pXt.1.2)
      (fun α => (P.1 pX).1 (τIndex α)) (P.1 pX).2
      (iritaniZConnection X φX eX 𝔸 db ops pX.1.1 pX.1.2)
      (fun j α => (P.2.2 (pZ j)).1 (τIndex α)) (fun j => (P.2.2 (pZ j)).2)
      (fun j => iritaniZConnection cn.1 φZ eC 𝔸 db ops (pZ j).1.1 (pZ j).1.2) := by
  rename_i hInt hSm hGr hSup hAlg hFX hFZ hFK hLK hτ
  let e := (eqToIso h).toAlgEquiv
  let C := (equivariantCurveLattice ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g).2.1.1
  have hhg := @actualPullbackIntertwining_specialize _ (fun _ _ e => (eqToIso e).toAlgEquiv) X I hInt hSm r hr hcodim
    gKir hKir ιX ιZ bX bZ hFX hFZ KIdx(ιX,ιZ,r) hFK τIndex db ω bXt
    R hτ zK aK QK bK opsK (fun i k => E₀ (.inl i) k)
    (fun j i k => E₀ (.inr ⟨i.1, j, i.2⟩) k)
    (fun i => e (t (.inl i))) (fun j i => e (t (.inr ⟨i.1,j,i.2⟩))) ha g hg
  have hform := @hhg ℓX hℓX hiX ℓXt hℓXt hiXt grading hGr hSup 𝒜 hAlg F
  have hbases := hform
    AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
    LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt
    AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ
  have hparams := hbases τA z a Q b hpres ops hb
  have hs := hparams pXt pX pZ h
  have hw := divisorChild4Weights_chi_w X I r hr hcodim g gKir
  have hf := divisorChild4Weights_fst X I r hr hcodim g gKir
  have hgen := hs hK.1 hK.2.1 hK.2.2.1
  have hbulk := hgen hK.2.2.2.1 hK.2.2.2.2.1 hK.2.2.2.2.2.1
  have hh := hbulk
    (by
      intro ξ x
      let w := divisorChild4Weights X I r hr hcodim g gKir
      have hχ : w.2.1 ξ = (w.1 ξ).comp C.subtype :=
        (hw ξ).1.trans (congrArg (fun χ => AddMonoidHom.comp χ C.subtype) (hf ξ).symm)
      exact (congrArg (fun χ => e (ops.curveDerivation χ (w.2.2 ξ) x)) hχ).trans
        (hK.2.2.2.2.2.2.1 (w.1 ξ) (w.2.2 ξ) x))
    hK.2.2.2.2.2.2.2.1 hK.2.2.2.2.2.2.2.2.1 hK.2.2.2.2.2.2.2.2.2
  have hT (i : KIdx(ιX,ιZ,r)) := (pullbackIntertwining_mapRange_symm
    (TopCat.of (ComplexPoint (X̃).over)) (bXt i)).symm
  have hX (i : Σ q, ιX q) := complexBettiToTauCeti_symm_of_eq
    (TopCat.of (ComplexPoint X.over)) i.1 (bX i.1 i.2)
  have hZ (i : Σ q, ιZ q) :=
    (congrArg (complexBettiToTauCeti (TopCat.of (ComplexPoint cn.1.over))).symm
      (ordinaryCohomologyPullback_of (Point.continuousMap cn.2.1.hom) i.1 (bZ i.1 i.2))).trans
        (complexBettiToTauCeti_symm_of_eq (TopCat.of (ComplexPoint cn.1.over)) i.1 _)
  have hhT := hh (by
    have heq := ParameterSubstitutionData.coordinates_def X cn.1 I cn.2.1 r hr hcodim g ω
      cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F _ pXt
    exact (congrArg (fun u : Fin (LXt + 1) → 𝔸 =>
      ∑ l, (quantumPoincareBasis (X̃) φXt).1 l ⊗ₜ[ℂ] u l) heq).trans
      (hpXt.trans (Finset.sum_congr rfl fun i _ =>
        congrArg₂ (TensorProduct.tmul ℂ) (hT i) (rfl : b (τIndex i) = b (τIndex i)))))
  have hhX := hhT (by
    have heq := ParameterSubstitutionData.coordinates_def X cn.1 I cn.2.1 r hr hcodim g ω
      cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F _ pX
    exact (congrArg (fun u : Fin (LX + 1) → 𝔸 =>
      ∑ l, (quantumPoincareBasis X φX).1 l ⊗ₜ[ℂ] u l) heq).trans
      (hpX.trans (Finset.sum_congr rfl fun i _ =>
        congrArg₂ (TensorProduct.tmul ℂ) (hX i) (e.symm_apply_apply (t (.inl i))).symm)))
  have hres := hhX (by
    intro j
    have heq := ParameterSubstitutionData.coordinates_def X cn.1 I cn.2.1 r hr hcodim g ω
      cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F _ (pZ j)
    exact (congrArg (fun u : Fin (LZ + 1) → 𝔸 =>
      ∑ l, (quantumPoincareBasis cn.1 φZ).1 l ⊗ₜ[ℂ] u l) heq).trans
      ((hpZ j).trans (Finset.sum_congr rfl fun i _ =>
        congrArg₂ (TensorProduct.tmul ℂ) (hZ i) (e.symm_apply_apply (t (.inr ⟨i.1,j,i.2⟩))).symm)))
  have hrow (i k : KIdx(ιX,ιZ,r)) : E i k = e.symm (E₀ i k) :=
    (e.symm_apply_apply (E i k)).symm.trans (congrArg e.symm (hE i k))
  have finished := finiteSlicePullbackIntertwining_congr_rows hres
    (funext hT) (funext hX) (funext hZ)
    (funext fun i => funext fun k => hrow (.inl i) k)
    (funext fun j => funext fun i => funext fun k =>
      hrow (.inr ⟨i.1,j,i.2⟩) k)
  exact finished

end

end HodgeAtoms
