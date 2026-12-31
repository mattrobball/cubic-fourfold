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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.connection_clause.iff.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.pullback_operators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.basis_change.operators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.intertwine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.star_scalar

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
/-- The connection equation passes to decomposition data carried along a linear change of the bulk
coordinates, provided the transported operators, z-connections and product equations are already
known: the three pulled-back connection operators are carried along the automorphism, and the
intertwine assembly closes each of the three components. -/
theorem iritaniConnectionClause_transport_assemble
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
    (P : Matrix (Fin (LXt + 1)) (Fin (LXt + 1)) ℂ)
    (D : IritaniDecompositionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt ψ eXt hψ hunitψ jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ hg _hstruct)
    (D' : IritaniDecompositionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ hg _hstruct)
    (σ : 𝔸 ≃ₐ[ℂ] 𝔸)
    (hΨ : ∀ x, D'.2.2.1 (σ.toLinearEquiv.lTensor Hℂ[X̃] x) =
      (σ.toLinearEquiv.lTensor Hℂ[X] (D.2.2.1 x).1,
        fun j => σ.toLinearEquiv.lTensor Hℂ[Z] ((D.2.2.1 x).2 j)))
    (s₀ : ParameterSubstitutionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
        grading 𝒜 F
        (IsLaurentCoefficientMap.ofBlowup AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
          LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt))
    (sXt : ParameterSubstitutionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
        grading 𝒜 F
        (IsLaurentCoefficientMap.ofBlowup AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
          LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt))
    (h : IritaniConnectionClause X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ τA z a Q b hpres ops hb s₀ hg _hstruct D)
    (κX : (letI : ModObj (Grp.X Ttor) W[X.over,I] := gKir.action
        letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X.over,I]) :=
          CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
        letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
          MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
        letI := complexPoint_continuousSMul W[X.over,I]
        borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2) → Hℂ[X])
    (κXt : (letI : ModObj (Grp.X Ttor) W[X.over,I] := gKir.action
        letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X.over,I]) :=
          CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
        letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
          MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
        letI := complexPoint_continuousSMul W[X.over,I]
        borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2) → Hℂ[X̃])
    (κZ : (letI : ModObj (Grp.X Ttor) W[X.over,I] := gKir.action
        letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X.over,I]) :=
          CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
        letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
          MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
        letI := complexPoint_continuousSMul W[X.over,I]
        borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2) → Hℂ[Z])
    (χ : (letI : ModObj (Grp.X Ttor) W[X.over,I] := gKir.action
        letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X.over,I]) :=
          CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
        letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
          MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
        letI := complexPoint_continuousSMul W[X.over,I]
        borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2) →
      (equivariantCurveLattice ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g).2.1.1 →+ ℂ)
    (w : (letI : ModObj (Grp.X Ttor) W[X.over,I] := gKir.action
        letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X.over,I]) :=
          CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
        letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
          MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
        letI := complexPoint_continuousSMul W[X.over,I]
        borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2) → ℂ)
    (oprX : ∀ s, (admissibleParameterPullback X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ τA z a Q b hpres ops hb).1 s = parameterPullbackOperators 𝔸 db ops (quantumPoincareBasis X φX).1
      s.1.1 s.1.2 κX χ w)
    (oprXt : ∀ s, (admissibleParameterPullback X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ τA z a Q b hpres ops hb).2.1 s = parameterPullbackOperators 𝔸 db ops
      (quantumPoincareBasis (X̃) φXt).1 s.1.1 s.1.2 κXt χ w)
    (oprZ : ∀ s, (admissibleParameterPullback X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ τA z a Q b hpres ops hb).2.2 s = parameterPullbackOperators 𝔸 db ops (quantumPoincareBasis Z φZ).1
      s.1.1 s.1.2 κZ χ w)
    (hspX : (∀ α f, (parameterPullbackOperators 𝔸 db ops (quantumPoincareBasis X φX).1
        D'.1.1.1 D'.1.1.2 κX χ w).1 (jXt α) (σ.toLinearEquiv.lTensor Hℂ[X] f) =
          σ.toLinearEquiv.lTensor Hℂ[X]
            (∑ β, P β α • (parameterPullbackOperators 𝔸 db ops (quantumPoincareBasis X φX).1
              D.1.1.1 D.1.1.2 κX χ w).1 (jXt β) f)) ∧
      ∀ ξ f, (parameterPullbackOperators 𝔸 db ops (quantumPoincareBasis X φX).1
        D'.1.1.1 D'.1.1.2 κX χ w).2 ξ (σ.toLinearEquiv.lTensor Hℂ[X] f) =
          σ.toLinearEquiv.lTensor Hℂ[X]
            ((parameterPullbackOperators 𝔸 db ops (quantumPoincareBasis X φX).1
              D.1.1.1 D.1.1.2 κX χ w).2 ξ f))
    (hspXt : (∀ α f, (parameterPullbackOperators 𝔸 db ops (quantumPoincareBasis (X̃) φXt).1
        sXt.1.1 sXt.1.2 κXt χ w).1 (jXt α) (σ.toLinearEquiv.lTensor Hℂ[X̃] f) =
          σ.toLinearEquiv.lTensor Hℂ[X̃]
            (∑ β, P β α • (parameterPullbackOperators 𝔸 db ops (quantumPoincareBasis (X̃) φXt).1
              s₀.1.1 s₀.1.2 κXt χ w).1 (jXt β) f)) ∧
      ∀ ξ f, (parameterPullbackOperators 𝔸 db ops (quantumPoincareBasis (X̃) φXt).1
        sXt.1.1 sXt.1.2 κXt χ w).2 ξ (σ.toLinearEquiv.lTensor Hℂ[X̃] f) =
          σ.toLinearEquiv.lTensor Hℂ[X̃]
            ((parameterPullbackOperators 𝔸 db ops (quantumPoincareBasis (X̃) φXt).1
              s₀.1.1 s₀.1.2 κXt χ w).2 ξ f))
    (hspZ : ∀ j, (∀ α f, (parameterPullbackOperators 𝔸 db ops (quantumPoincareBasis Z φZ).1
        (D'.2.1 j).1.1 (D'.2.1 j).1.2 κZ χ w).1 (jXt α) (σ.toLinearEquiv.lTensor Hℂ[Z] f) =
          σ.toLinearEquiv.lTensor Hℂ[Z]
            (∑ β, P β α • (parameterPullbackOperators 𝔸 db ops (quantumPoincareBasis Z φZ).1
              (D.2.1 j).1.1 (D.2.1 j).1.2 κZ χ w).1 (jXt β) f)) ∧
      ∀ ξ f, (parameterPullbackOperators 𝔸 db ops (quantumPoincareBasis Z φZ).1
        (D'.2.1 j).1.1 (D'.2.1 j).1.2 κZ χ w).2 ξ (σ.toLinearEquiv.lTensor Hℂ[Z] f) =
          σ.toLinearEquiv.lTensor Hℂ[Z]
            ((parameterPullbackOperators 𝔸 db ops (quantumPoincareBasis Z φZ).1
              (D.2.1 j).1.1 (D.2.1 j).1.2 κZ χ w).2 ξ f))
    (hzXt : ∀ (f : Hℂ[X̃] ⊗[ℂ] 𝔸),
      pullbackZConnection 𝔸 db ops (TopologicalSpace.dim (X̃).over.left)
        (DirectSum.of _ 2 (complexifiedTangentChernClass (X̃))) (quantumPoincareBasis (X̃) φXt).1 eXt
        sXt.1.1 sXt.1.2 (σ.toLinearEquiv.lTensor Hℂ[X̃] f) =
          σ.toLinearEquiv.lTensor Hℂ[X̃]
            (pullbackZConnection 𝔸 db ops (TopologicalSpace.dim (X̃).over.left)
              (DirectSum.of _ 2 (complexifiedTangentChernClass (X̃)))
              (quantumPoincareBasis (X̃) φXt).1 eXt s₀.1.1 s₀.1.2 f))
    (hzX : ∀ (f : Hℂ[X] ⊗[ℂ] 𝔸),
      pullbackZConnection 𝔸 db ops (TopologicalSpace.dim X.over.left)
        (DirectSum.of _ 2 (complexifiedTangentChernClass X)) (quantumPoincareBasis X φX).1 eX
        D'.1.1.1 D'.1.1.2 (σ.toLinearEquiv.lTensor Hℂ[X] f) =
          σ.toLinearEquiv.lTensor Hℂ[X]
            (pullbackZConnection 𝔸 db ops (TopologicalSpace.dim X.over.left)
              (DirectSum.of _ 2 (complexifiedTangentChernClass X))
              (quantumPoincareBasis X φX).1 eX D.1.1.1 D.1.1.2 f))
    (hzZ : ∀ j, ∀ (f : Hℂ[Z] ⊗[ℂ] 𝔸),
      pullbackZConnection 𝔸 db ops (TopologicalSpace.dim Z.over.left)
        (DirectSum.of _ 2 (complexifiedTangentChernClass Z)) (quantumPoincareBasis Z φZ).1 eC
        (D'.2.1 j).1.1 (D'.2.1 j).1.2 (σ.toLinearEquiv.lTensor Hℂ[Z] f) =
          σ.toLinearEquiv.lTensor Hℂ[Z]
            (pullbackZConnection 𝔸 db ops (TopologicalSpace.dim Z.over.left)
              (DirectSum.of _ 2 (complexifiedTangentChernClass Z))
              (quantumPoincareBasis Z φZ).1 eC (D.2.1 j).1.1 (D.2.1 j).1.2 f)) :
    IritaniConnectionClause X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ τA z a Q b hpres ops hb sXt hg _hstruct D' := by
  letI : TopologicalSpace 𝔸 := τA
  -- (a) open both sides of the clause hypothesis through the defining iff
  have h1 := (iritaniConnectionClause_iff X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
    grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
    LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ
    τA z a Q b hpres ops hb s₀ hg _hstruct D).mp h
  dsimp only [] at h1
  obtain ⟨hC1, hC2, hC3⟩ := h1
  -- (a) close the goal through the iff, (d) assemble the three sides
  refine (iritaniConnectionClause_iff X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
    grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
    LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ
    τA z a Q b hpres ops hb sXt hg _hstruct D').mpr ?_
  dsimp only []
  let pull := (admissibleParameterPullback X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ τA z a Q b hpres ops hb)
  let tXt : Hℂ[X̃] ⊗[ℂ] 𝔸 ≃ₗ[ℂ] Hℂ[X̃] ⊗[ℂ] 𝔸 := σ.toLinearEquiv.lTensor Hℂ[X̃]
  let tX : Hℂ[X] ⊗[ℂ] 𝔸 ≃ₗ[ℂ] Hℂ[X] ⊗[ℂ] 𝔸 := σ.toLinearEquiv.lTensor Hℂ[X]
  let tZ : Hℂ[Z] ⊗[ℂ] 𝔸 ≃ₗ[ℂ] Hℂ[Z] ⊗[ℂ] 𝔸 := σ.toLinearEquiv.lTensor Hℂ[Z]
  refine ⟨?_, ?_, ?_⟩
  · intro α f
    let aA : Hℂ[X̃] ⊗[ℂ] 𝔸 → Hℂ[X̃] ⊗[ℂ] 𝔸 := (pull.2.1 sXt).1 (jXt α)
    let aB : Hℂ[X] ⊗[ℂ] 𝔸 → Hℂ[X] ⊗[ℂ] 𝔸 := (pull.1 D'.1).1 (jXt α)
    let aC : Fin (r - 1) → Hℂ[Z] ⊗[ℂ] 𝔸 → Hℂ[Z] ⊗[ℂ] 𝔸 :=
      fun j => (pull.2.2 (D'.2.1 j)).1 (jXt α)
    refine decomposition_intertwine_basisChange D.2.2.1 D'.2.2.1
      tXt tX tZ
      hΨ (fun β => P β α)
      (fun β => (pull.2.1 s₀).1 (jXt β))
      (fun β => (pull.1 D.1).1 (jXt β))
      (fun β j => (pull.2.2 (D.2.1 j)).1 (jXt β))
      aA aB aC
      ?_ ?_ ?_ ?_ f
    · intro x
      rw [show aA = (pull.2.1 sXt).1 (jXt α) from rfl, oprXt sXt, oprXt s₀]
      exact hspXt.1 α x
    · intro x
      rw [show aB = (pull.1 D'.1).1 (jXt α) from rfl, oprX D'.1, oprX D.1]
      exact hspX.1 α x
    · intro j x
      rw [show aC j = (pull.2.2 (D'.2.1 j)).1 (jXt α) from rfl, oprZ (D'.2.1 j), oprZ (D.2.1 j)]
      exact (hspZ j).1 α x
    · intro β x
      exact hC1 β x
  · intro ξ f
    let aA : Hℂ[X̃] ⊗[ℂ] 𝔸 → Hℂ[X̃] ⊗[ℂ] 𝔸 := (pull.2.1 sXt).2 ξ
    let aB : Hℂ[X] ⊗[ℂ] 𝔸 → Hℂ[X] ⊗[ℂ] 𝔸 := (pull.1 D'.1).2 ξ
    let aC : Fin (r - 1) → Hℂ[Z] ⊗[ℂ] 𝔸 → Hℂ[Z] ⊗[ℂ] 𝔸 :=
      fun j => (pull.2.2 (D'.2.1 j)).2 ξ
    refine decomposition_intertwine_basisChange D.2.2.1 D'.2.2.1
      tXt tX tZ
      hΨ (fun _ : Fin 1 => 1)
      (fun _ : Fin 1 => (pull.2.1 s₀).2 ξ)
      (fun _ : Fin 1 => (pull.1 D.1).2 ξ)
      (fun _ : Fin 1 => fun j => (pull.2.2 (D.2.1 j)).2 ξ)
      aA aB aC
      ?_ ?_ ?_ ?_ f
    · intro x
      rw [Fin.sum_univ_one, one_smul, show aA = (pull.2.1 sXt).2 ξ from rfl, oprXt sXt, oprXt s₀]
      exact hspXt.2 ξ x
    · intro x
      rw [Fin.sum_univ_one, one_smul, show aB = (pull.1 D'.1).2 ξ from rfl, oprX D'.1, oprX D.1]
      exact hspX.2 ξ x
    · intro j x
      rw [Fin.sum_univ_one, one_smul, show aC j = (pull.2.2 (D'.2.1 j)).2 ξ from rfl,
        oprZ (D'.2.1 j), oprZ (D.2.1 j)]
      exact (hspZ j).2 ξ x
    · intro _ x
      exact hC2 ξ x
  · intro f
    let aA : Hℂ[X̃] ⊗[ℂ] 𝔸 → Hℂ[X̃] ⊗[ℂ] 𝔸 :=
      iritaniZConnection (X̃) φXt eXt 𝔸 db ops sXt.1.1 sXt.1.2
    let aB : Hℂ[X] ⊗[ℂ] 𝔸 → Hℂ[X] ⊗[ℂ] 𝔸 :=
      iritaniZConnection X φX eX 𝔸 db ops D'.1.1.1 D'.1.1.2
    let aC : Fin (r - 1) → Hℂ[Z] ⊗[ℂ] 𝔸 → Hℂ[Z] ⊗[ℂ] 𝔸 :=
      fun j => iritaniZConnection Z φZ eC 𝔸 db ops (D'.2.1 j).1.1 (D'.2.1 j).1.2
    refine decomposition_intertwine_basisChange D.2.2.1 D'.2.2.1
      tXt tX tZ
      hΨ (fun _ : Fin 1 => 1)
      (fun _ : Fin 1 => iritaniZConnection (X̃) φXt eXt 𝔸 db ops s₀.1.1 s₀.1.2)
      (fun _ : Fin 1 => iritaniZConnection X φX eX 𝔸 db ops D.1.1.1 D.1.1.2)
      (fun _ : Fin 1 => fun j => iritaniZConnection Z φZ eC 𝔸 db ops (D.2.1 j).1.1 (D.2.1 j).1.2)
      aA aB aC
      ?_ ?_ ?_ ?_ f
    · intro x
      rw [Fin.sum_univ_one, one_smul]
      exact hzXt x
    · intro x
      rw [Fin.sum_univ_one, one_smul]
      exact hzX x
    · intro j x
      rw [Fin.sum_univ_one, one_smul]
      exact hzZ j x
    · intro _ x
      exact hC3 x


set_option cleanup.letToHave false in
/-- The connection equation passes to decomposition data carried along a linear change of the bulk
coordinates. -/
theorem iritaniConnectionClause_transport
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
    (hs : ∀ x y, D'.1.1.2 x y = σ.toLinearEquiv.rTensor Hℂ[X]
      (D.1.1.2 ((σ.toLinearEquiv.rTensor Hℂ[X]).symm x) ((σ.toLinearEquiv.rTensor Hℂ[X]).symm y)))
    (hsς : ∀ j, ∀ x y, (D'.2.1 j).1.2 x y = σ.toLinearEquiv.rTensor Hℂ[Z]
      ((D.2.1 j).1.2 ((σ.toLinearEquiv.rTensor Hℂ[Z]).symm x) ((σ.toLinearEquiv.rTensor Hℂ[Z]).symm y)))
    (hΨ : ∀ x, D'.2.2.1 (σ.toLinearEquiv.lTensor Hℂ[X̃] x) =
      (σ.toLinearEquiv.lTensor Hℂ[X] (D.2.2.1 x).1,
        fun j => σ.toLinearEquiv.lTensor Hℂ[Z] ((D.2.2.1 x).2 j)))
    (hσb : ∀ α x, ops.bulkDerivative (jXt α) (σ x) =
      σ (∑ β, P β α • ops.bulkDerivative (jXt β) x))
    (hσc : ∀ χ w x, ops.curveDerivation χ w (σ x) = σ (ops.curveDerivation χ w x))
    (hσz : ∀ x, ops.zEuler (σ x) = σ (ops.zEuler x))
    (hσf : @IsBulkFreeSubstitution 𝔸 _ _ τA _ _ db z a Q b ops σ.toAlgHom (bulkLinearSubstitution b jXt P))
    (s₀ : ParameterSubstitutionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
        grading 𝒜 F
        (IsLaurentCoefficientMap.ofBlowup AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
          LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt))
    (sXt : ParameterSubstitutionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
        grading 𝒜 F
        (IsLaurentCoefficientMap.ofBlowup AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
          LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt))
    (hu : ∀ α, sXt.1.1 α = σ (s₀.1.1 α))
    (hus : ∀ x y, sXt.1.2 x y = σ.toLinearEquiv.rTensor Hℂ[X̃]
      (s₀.1.2 ((σ.toLinearEquiv.rTensor Hℂ[X̃]).symm x) ((σ.toLinearEquiv.rTensor Hℂ[X̃]).symm y)))
    (h : IritaniConnectionClause X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ τA z a Q b hpres ops hb s₀ hg _hstruct D) :
    IritaniConnectionClause X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ τA z a Q b hpres ops hb sXt hg _hstruct D' := by
  letI : TopologicalSpace 𝔸 := τA
  -- (b) one shared choice of degree-two classes, characters and weights
  obtain ⟨κX, κXt, κZ, χ, w, _hκX, _hκXt, _hκZ, oprX, oprXt, oprZ⟩ :=
    admissibleParameterPullback_eq_operators X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ
      τA z a Q b hpres ops hb
  -- the bulk-free substitution fixes the Euler coordinate
  have hz : σ z = z := hσf.1.2.1
  -- (c) the scalar rules of the source products, from the property parts of the parameters
  have hscalarZ (j : Fin (r - 1)) :
      ∀ (c : ℂ) x y, (D.2.1 j).1.2 (c • x) y = c • (D.2.1 j).1.2 x y := by
    obtain ⟨parityPieces, parityDecomposition, pairingExtension, hpar, v, u', expV, cEval, hadm⟩ :=
      (D.2.1 j).2
    haveI : FiniteDimensional ℂ Hℂ[Z] := Module.Finite.of_basis (quantumPoincareBasis Z φZ).1
    rw [admissibleSubstitution.eq_def] at hadm
    obtain ⟨_, hfil⟩ := hadm
    exact fun c x y => filteredSubstitution_star_smul_left hfil c x y
  have hscalarX : ∀ (c : ℂ) x y, D.1.1.2 (c • x) y = c • D.1.1.2 x y := by
    obtain ⟨parityPieces, parityDecomposition, pairingExtension, hpar, v, u', expV, cEval, hadm⟩ :=
      D.1.2
    haveI : FiniteDimensional ℂ Hℂ[X] := Module.Finite.of_basis (quantumPoincareBasis X φX).1
    rw [admissibleSubstitution.eq_def] at hadm
    obtain ⟨_, hfil⟩ := hadm
    exact fun c x y => filteredSubstitution_star_smul_left hfil c x y
  have hscalar₀ : ∀ (c : ℂ) x y, s₀.1.2 (c • x) y = c • s₀.1.2 x y := by
    obtain ⟨parityPieces, parityDecomposition, pairingExtension, hpar, v, u', expV, cEval, hadm⟩ :=
      s₀.2
    haveI : FiniteDimensional ℂ Hℂ[X̃] := Module.Finite.of_basis (quantumPoincareBasis (X̃) φXt).1
    rw [admissibleSubstitution.eq_def] at hadm
    obtain ⟨_, hfil⟩ := hadm
    exact fun c x y => filteredSubstitution_star_smul_left hfil c x y
  -- the three operators, each carried along `σ`, one coefficient family per variety
  have hspX := parameterPullbackOperators_transport 𝔸 db ops (quantumPoincareBasis X φX).1
    D.1.1.1 D'.1.1.1 D.1.1.2 D'.1.1.2 κX χ w σ hz hτ hscalarX hs jXt P hσb hσc
  have hspXt := parameterPullbackOperators_transport 𝔸 db ops
    (quantumPoincareBasis (X̃) φXt).1 s₀.1.1 sXt.1.1 s₀.1.2 sXt.1.2 κXt χ w σ hz hu hscalar₀ hus
    jXt P hσb hσc
  have hspZ (j : Fin (r - 1)) := parameterPullbackOperators_transport 𝔸 db ops
    (quantumPoincareBasis Z φZ).1 (D.2.1 j).1.1 (D'.2.1 j).1.1 (D.2.1 j).1.2 (D'.2.1 j).1.2 κZ χ w
    σ hz (hς j) (hscalarZ j) (hsς j) jXt P hσb hσc
  -- the three `z`-connections, each carried along `σ`
  have hzXt := pullbackZConnection_transport
    (V := fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint (X̃).over)) n)
    𝔸 db ops (TopologicalSpace.dim (X̃).over.left)
    (DirectSum.of _ 2 (complexifiedTangentChernClass (X̃))) (quantumPoincareBasis (X̃) φXt).1 eXt
    s₀.1.1 sXt.1.1 s₀.1.2 sXt.1.2 σ hz hu hus hσz
  have hzX := pullbackZConnection_transport
    (V := fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint X.over)) n)
    𝔸 db ops (TopologicalSpace.dim X.over.left)
    (DirectSum.of _ 2 (complexifiedTangentChernClass X)) (quantumPoincareBasis X φX).1 eX
    D.1.1.1 D'.1.1.1 D.1.1.2 D'.1.1.2 σ hz hτ hs hσz
  have hzZ (j : Fin (r - 1)) := pullbackZConnection_transport
    (V := fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Z.over)) n)
    𝔸 db ops (TopologicalSpace.dim Z.over.left)
    (DirectSum.of _ 2 (complexifiedTangentChernClass Z)) (quantumPoincareBasis Z φZ).1 eC
    (D.2.1 j).1.1 (D'.2.1 j).1.1 (D.2.1 j).1.2 (D'.2.1 j).1.2 σ hz (hς j) (hsς j) hσz
  -- (a) close the goal through the iff, (d) assemble the three sides
  exact iritaniConnectionClause_transport_assemble X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir hg AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ τA z a Q b hpres ops hb _hstruct ψ hψ hunitψ P D D' σ hΨ s₀ sXt h κX κXt κZ χ w oprX oprXt oprZ hspX hspXt hspZ hzXt hzX hzZ
end

end HodgeAtoms
