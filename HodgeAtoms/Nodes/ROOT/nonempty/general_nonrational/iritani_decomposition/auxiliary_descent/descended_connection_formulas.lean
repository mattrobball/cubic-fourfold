module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.reduced_novikov_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.xy_free_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.decomposition_data
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalDivisorClass
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_connection_formulas.initial_columns
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_connection_formulas.combined_jacobian_entries
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.quantum_module_of_coefficient_operators.api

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
local notation "Center[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "HCat" => fun (U : TopCat) n =>
  U.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n
local notation "Hℂ[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n

local notation "BlCohomology[" X "," I "]" =>
  ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Bl[X,I])) n

section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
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
/-- The operator identities and pairings for the native decomposition data. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_connection_formulas.0.HodgeAtoms.descendedConnectionEquations"]
def descendedConnectionEquations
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
      LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ hg hstruct) : Prop :=
  let lat := equivariantCurveLattice ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g
  letI : ModObj (Grp.X Ttor) W[X.over,I] := gKir.action
  letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W[X.over,I]
  let ΞW : Type :=
    borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2
  let betti (T : TopCat) (n : ℕ) : HCat T n ≃ₗ[ℂ] Singular.Cohomology ℂ T n :=
    ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
      (bettiHcCochainIso ℂ T)).toLinearEquiv
  let compare (T : TopCat) := betti T 2
  let κX (ξ : ΞW) : Singular.Cohomology ℂ (TopCat.of (ComplexPoint X.over)) 2 :=
    compare (TopCat.of (ComplexPoint X.over)) (ConcreteCategory.hom (kirwanMapX gKir 2) ξ)
  let κXt (ξ : ΞW) :=
    compare (TopCat.of (ComplexPoint Bl[X.over,I]))
      (ConcreteCategory.hom (kirwanMapXTilde hKir 2) ξ)
  let dZ := TopologicalSpace.dim Z.over.left
  letI : SmoothOfRelativeDimension dZ Z.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left) Z.over.hom)
  letI : SecondCountableTopology (ComplexPoint Z.over) :=
    AlgebraicGeometry.ComplexPoint.secondCountableTopology (X := Z.over)
  let ρZ := complexIntegralClass (TopCat.of (ComplexPoint Z.over)) 2
    (algebraicVectorBundleFirstChernClass Z.over dZ r N)
  let iZ : Z.over ⟶ W[X.over,I] := eZ.hom ≫ gKir.centerComponent
  let hfix (t : ℂˣ) (z : ComplexPoint Z.over) :
      t • Point.map iZ z = Point.map iZ z :=
    (masterFixedInclusion_equivariant gKir (eZ.hom ≫ coprod.inr) (iF := iZ)
      (by simp only [iZ, Category.assoc, coprod.inr_desc]) t z).symm
  let κZ (ξ : ΞW) : Singular.Cohomology ℂ (TopCat.of (ComplexPoint Z.over)) 2 :=
    compare (TopCat.of (ComplexPoint Z.over))
      (ConcreteCategory.hom (kappaZ Z.over W[X.over,I] iZ hfix ρZ r hr) ξ)
  let NX := oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)
  let unpack : (NX × (Fin 3 → ℤ)) →+ MasterCurveCoordinate NX :=
    (MasterCurveCoordinate.finAddEquiv NX).symm.toAddMonoidHom
  let weight (ξ : ΞW) : (NX × (Fin 3 → ℤ)) →+ ℂ :=
    (masterNumericalCharacter W[X.over,I] ξ
      (masterNumericalPairingKernel X.over I r hr hcodim gKir ξ)).comp
      ((masterCurveCoordinates X.over I r hr hcodim gKir).symm.toAddMonoidHom.comp unpack)
  let s := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
  let χ (ξ : ΞW) : lat.2.1.1 →+ ℂ := (weight ξ).comp lat.2.1.1.subtype
  let w (ξ : ΞW) : ℂ := weight ξ (0, ![0, -1, 1]) / (s : ℂ)
  letI : TopologicalSpace 𝔸 := τA
  let M := laurentQuantumModules X Z I eZ r hr hcodim g gKir hKir ω
    ℓX hℓX hiX ℓXt hℓXt hiXt db AX hAX AXt hAXt
    LX φX eX hφX hunitX jX hjX hdegreeX LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt
    N hN AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ τA z a Q b ops hpres
  let ξq : ΞW := -(borelLambda (ComplexPoint W[X.over,I]) ℂ) 2
  let uX : Fin (LX + 1) → 𝔸 := D.1.1.1
  let uZ (j : Fin (r - 1)) : Fin (LZ + 1) → 𝔸 := (D.2.1 j).1.1
  let starX := D.1.1.2
  let starZ (j : Fin (r - 1)) := (D.2.1 j).1.2
  let pullX := parameterPullbackOperators 𝔸 db ops (quantumPoincareBasis X φX).1
    uX starX (fun ξ => DirectSum.of (fun n => Singular.Cohomology ℂ
      (TopCat.of (ComplexPoint X.over)) n) 2 (κX ξ)) χ w
  let pullZ (j : Fin (r - 1)) := parameterPullbackOperators 𝔸 db ops (quantumPoincareBasis Z φZ).1
    (uZ j) (starZ j) (fun ξ => DirectSum.of (fun n => Singular.Cohomology ℂ
      (TopCat.of (ComplexPoint Z.over)) n) 2 (κZ ξ)) χ w
  let swapX : Hℂ[X] ⊗[ℂ] 𝔸 ≃ₗ[ℂ] 𝔸 ⊗[ℂ] Hℂ[X] := TensorProduct.comm ℂ Hℂ[X] 𝔸
  let swapZ : Hℂ[Z] ⊗[ℂ] 𝔸 ≃ₗ[ℂ] 𝔸 ⊗[ℂ] Hℂ[Z] := TensorProduct.comm ℂ Hℂ[Z] 𝔸
  let uVecX : Hℂ[X] ⊗[ℂ] 𝔸 := ∑ l, (quantumPoincareBasis X φX).1 l ⊗ₜ[ℂ] uX l
  let uVecZ (j : Fin (r - 1)) : Hℂ[Z] ⊗[ℂ] 𝔸 := ∑ l, (quantumPoincareBasis Z φZ).1 l ⊗ₜ[ℂ] uZ j l
  let starUX (y f : Hℂ[X] ⊗[ℂ] 𝔸) : Hℂ[X] ⊗[ℂ] 𝔸 :=
    swapX.symm (starX (swapX y) (swapX f))
  let starUZ (j : Fin (r - 1)) (y f : Hℂ[Z] ⊗[ℂ] 𝔸) : Hℂ[Z] ⊗[ℂ] 𝔸 :=
    swapZ.symm (starZ j (swapZ y) (swapZ f))
  let zX := iritaniZConnection X φX eX 𝔸 db ops uX starX
  let zZ (j : Fin (r - 1)) := iritaniZConnection Z φZ eC 𝔸 db ops (uZ j) (starZ j)
  let μX : Hℂ[X] →ₗ[ℂ] Hℂ[X] := DirectSum.toModule ℂ ℕ Hℂ[X]
    (fun n => ((n : ℂ) / 2 - (TopologicalSpace.dim X.over.left : ℂ) / 2) •
      DirectSum.lof ℂ ℕ (fun i => Singular.Cohomology ℂ (TopCat.of (ComplexPoint X.over)) i) n)
  let μXt : Hℂ[X̃] →ₗ[ℂ] Hℂ[X̃] :=
    DirectSum.toModule ℂ ℕ Hℂ[X̃]
      (fun n => ((n : ℂ) / 2 - (TopologicalSpace.dim (X̃).over.left : ℂ) / 2) •
        DirectSum.lof ℂ ℕ (fun i =>
          Singular.Cohomology ℂ (TopCat.of (ComplexPoint (X̃).over)) i) n)
  let EXt := pullbackEulerField 𝔸 (DirectSum.of _ 2 (complexifiedTangentChernClass (X̃)))
    (quantumPoincareBasis (X̃) φXt).1 eXt (fun i => b (jXt i))
  let μZ : Hℂ[Z] →ₗ[ℂ] Hℂ[Z] := DirectSum.toModule ℂ ℕ Hℂ[Z]
    (fun n => ((n : ℂ) / 2 - (TopologicalSpace.dim Z.over.left : ℂ) / 2) •
      DirectSum.lof ℂ ℕ (fun i => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Z.over)) i) n)
  let EX := pullbackEulerField 𝔸 (DirectSum.of _ 2 (complexifiedTangentChernClass X))
    (quantumPoincareBasis X φX).1 eX uX
  let EZ (j : Fin (r - 1)) :=
    pullbackEulerField 𝔸 (DirectSum.of _ 2 (complexifiedTangentChernClass Z))
      (quantumPoincareBasis Z φZ).1 eC (uZ j)
  let divisorConnections : Prop :=
    (∀ (ξW : ΞW) (f : Hℂ[X̃] ⊗[ℂ] 𝔸),
      M.2.1.2.2.2.1 ξW f =
        (LinearMap.lTensor Hℂ[X̃]
          (LinearMap.mulLeft ℂ z ∘ₗ ops.curveDerivation (χ ξW) (w ξW))) f +
          M.2.1.1 ((DirectSum.of _ 2 (κXt ξW)) ⊗ₜ[ℂ] (1 : 𝔸)) f) ∧
    (∀ (ξW : ΞW) (f : Hℂ[X] ⊗[ℂ] 𝔸),
      M.1.2.2.2.1 ξW f =
        (LinearMap.lTensor Hℂ[X]
          (LinearMap.mulLeft ℂ z ∘ₗ ops.curveDerivation (χ ξW) (w ξW))) f +
          M.1.1 ((DirectSum.of _ 2 (κX ξW)) ⊗ₜ[ℂ] (1 : 𝔸)) f) ∧
    (∀ (ξW : ΞW) (f : Hℂ[Z] ⊗[ℂ] 𝔸),
      M.2.2.2.2.2.1 ξW f =
        (LinearMap.lTensor Hℂ[Z]
          (LinearMap.mulLeft ℂ z ∘ₗ ops.curveDerivation (χ ξW) (w ξW))) f +
          M.2.2.1 ((DirectSum.of _ 2 (κZ ξW)) ⊗ₜ[ℂ] (1 : 𝔸)) f) ∧
    (∀ (ξW : ΞW) (f : Hℂ[X] ⊗[ℂ] 𝔸),
      pullX.2 ξW f =
        (LinearMap.lTensor Hℂ[X]
          (LinearMap.mulLeft ℂ z ∘ₗ ops.curveDerivation (χ ξW) (w ξW))) f +
          starUX ((DirectSum.of (fun n => Singular.Cohomology ℂ
                (TopCat.of (ComplexPoint X.over)) n) 2 (κX ξW)) ⊗ₜ[ℂ] (1 : 𝔸) +
            (LinearMap.lTensor Hℂ[X] (ops.curveDerivation (χ ξW) (w ξW))) uVecX) f) ∧
    (∀ (j : Fin (r - 1)) (ξW : ΞW) (f : Hℂ[Z] ⊗[ℂ] 𝔸),
      (pullZ j).2 ξW f =
        (LinearMap.lTensor Hℂ[Z]
          (LinearMap.mulLeft ℂ z ∘ₗ ops.curveDerivation (χ ξW) (w ξW))) f +
          starUZ j ((DirectSum.of (fun n => Singular.Cohomology ℂ
                (TopCat.of (ComplexPoint Z.over)) n) 2 (κZ ξW)) ⊗ₜ[ℂ] (1 : 𝔸) +
            (LinearMap.lTensor Hℂ[Z] (ops.curveDerivation (χ ξW) (w ξW))) (uVecZ j)) f) ∧
    (∀ ξ : Singular.Cohomology ℂ (TopCat.of (ComplexPoint X.over)) 2,
      ∃ ξW : ΞW, κX ξW = ξ ∧ ∀ v : Fin 3 → ℤ, weight ξW (0, v) = 0) ∧
    (∀ (ξW : ΞW), (∀ v : Fin 3 → ℤ, weight ξW (0, v) = 0) →
      κXt ξW =
        (AlgebraicTopology.Singular.cohomologyMap ℂ 2
          (TopCat.ofHom (Point.continuousMap
            (Over.homMk I.blowUpπ rfl : Bl[X.over,I] ⟶ X.over)))) (κX ξW)) ∧
    (∀ (ξW : ΞW), (∀ v : Fin 3 → ℤ, weight ξW (0, v) = 0) →
      κZ ξW =
        (AlgebraicTopology.Singular.cohomologyMap ℂ 2
          (TopCat.ofHom (Point.continuousMap
            (eZ.hom ≫ Over.homMk I.subschemeι rfl)))) (κX ξW)) ∧
    (χ ξq = 0 ∧ w ξq = -(s : ℂ)⁻¹ ∧ κX ξq = 0 ∧
      κZ ξq = -(((r : ℂ) - 1)⁻¹ • (compare (TopCat.of (ComplexPoint Z.over)) ρZ)) ∧
      κXt ξq =
        -((compare (TopCat.of (ComplexPoint Bl[X.over,I])))
          (masterExceptionalDivisorClass X.over I gKir)))
  let bulkConnections : Prop :=
    (∀ (k : {k : ℕ // 0 < k}) (f : Hℂ[X] ⊗[ℂ] 𝔸),
      pullX.1 k f =
        (LinearMap.lTensor Hℂ[X]
          (LinearMap.mulLeft ℂ z ∘ₗ ops.bulkDerivative k)) f +
          starUX ((LinearMap.lTensor Hℂ[X] (ops.bulkDerivative k)) uVecX) f) ∧
    (∀ (j : Fin (r - 1)) (k : {k : ℕ // 0 < k}) (f : Hℂ[Z] ⊗[ℂ] 𝔸),
      (pullZ j).1 k f =
        (LinearMap.lTensor Hℂ[Z]
          (LinearMap.mulLeft ℂ z ∘ₗ ops.bulkDerivative k)) f +
          starUZ j ((LinearMap.lTensor Hℂ[Z] (ops.bulkDerivative k)) (uVecZ j)) f) ∧
    (∀ i f, M.2.1.2.1 i f =
      (LinearMap.lTensor Hℂ[X̃] (LinearMap.mulLeft ℂ z ∘ₗ ops.bulkDerivative (jXt i))) f +
        M.2.1.1 ((quantumPoincareBasis (X̃) φXt).1 i ⊗ₜ[ℂ] (1 : 𝔸)) f)
  let zConnections : Prop :=
    (∀ l, ops.zEuler (uX l) = 0) ∧
    (∀ j l, ops.zEuler (uZ j l) = 0) ∧
    (∀ f, zX f =
      (LinearMap.lTensor Hℂ[X] (LinearMap.mulLeft ℂ z ∘ₗ ops.zEuler)) f +
        TensorProduct.map μX (LinearMap.mulLeft ℂ z) f - starUX EX f) ∧
    (∀ j f, zZ j f =
      (LinearMap.lTensor Hℂ[Z] (LinearMap.mulLeft ℂ z ∘ₗ ops.zEuler)) f +
        TensorProduct.map μZ (LinearMap.mulLeft ℂ z) f - starUZ j (EZ j) f) ∧
    (∀ f, M.2.1.2.2.1 f =
      (LinearMap.lTensor Hℂ[X̃] (LinearMap.mulLeft ℂ z ∘ₗ ops.zEuler)) f +
        TensorProduct.map μXt (LinearMap.mulLeft ℂ z) f - M.2.1.1 EXt f)
  let pairings : Prop :=
    (∀ i l (f h : 𝔸),
      let B := quantumPoincareBasis X φX
      M.1.2.2.2.2 (B.1 i ⊗ₜ[ℂ] f) (B.1 l ⊗ₜ[ℂ] h) =
        B.2.2 (B.1 i) (B.1 l) • (ops.reflect f * (if Odd (eX i) then ops.parity h else h))) ∧
    (∀ i l (f h : 𝔸),
      let B := quantumPoincareBasis (X̃) φXt
      M.2.1.2.2.2.2 (B.1 i ⊗ₜ[ℂ] f) (B.1 l ⊗ₜ[ℂ] h) =
        B.2.2 (B.1 i) (B.1 l) • (ops.reflect f * (if Odd (eXt i) then ops.parity h else h))) ∧
    (∀ i l (f h : 𝔸),
      let B := quantumPoincareBasis Z φZ
      M.2.2.2.2.2.2 (B.1 i ⊗ₜ[ℂ] f) (B.1 l ⊗ₜ[ℂ] h) =
        B.2.2 (B.1 i) (B.1 l) • (ops.reflect f * (if Odd (eC i) then ops.parity h else h)))
  divisorConnections ∧ bulkConnections ∧ zConnections ∧ pairings

set_option cleanup.letToHave false in
/-- The inverse and coefficientwise restriction properties of the native decomposition data. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_connection_formulas.0.HodgeAtoms.descendedCoefficientSupport"]
def descendedCoefficientSupport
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
      LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ hg hstruct) : Prop :=
  let lat := equivariantCurveLattice ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g
  let bcr := blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db
  let eta := coefficientExtensions X I r hr hcodim g ω ℓX hℓX hiX ℓXt hℓXt hiXt db
    AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
    LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt
  let FX : actualZBulkSeriesRing X AX hAX LX φX eX hφX hunitX →+* 𝔸 :=
    (((bcr.2.2.2.2.2.2.1).1.hom).toRingHom).comp eta.1
  let FXt : actualZBulkSeriesRing (X̃) AXt hAXt LXt φXt eXt hφXt hunitXt →+* 𝔸 :=
    (((bcr.2.2.2.2.2.2.2.1).1.hom).toRingHom).comp eta.2
  let FZ : actualZBulkSeriesRing Z AZ hAZ LZ φZ eC hφZ hunitZ →+* 𝔸 :=
    centerCoefficientExtensionHom X Z I eZ r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω N hN AZ hAZ LZ φZ eC hφZ hunitZ
      db jZ hjZ.injective hdZ ℓX hℓX ℓXt hℓXt
  letI : TopologicalSpace 𝔸 := τA
  let uX : Fin (LX + 1) → 𝔸 := D.1.1.1
  let uZ (j : Fin (r - 1)) : Fin (LZ + 1) → 𝔸 := (D.2.1 j).1.1
  let uVecX : Hℂ[X] ⊗[ℂ] 𝔸 := ∑ l, (quantumPoincareBasis X φX).1 l ⊗ₜ[ℂ] uX l
  let uVecZ (j : Fin (r - 1)) : Hℂ[Z] ⊗[ℂ] 𝔸 := ∑ l, (quantumPoincareBasis Z φZ).1 l ⊗ₜ[ℂ] uZ j l
  let colsX := descendedInitialColumns 𝔸 (C := lat.2.1.1) db
    (z := z) (a := a) (Q := Q) (b := b) ops (quantumPoincareBasis X φX).1 uX
  let colsZ (j : Fin (r - 1)) := descendedInitialColumns 𝔸 (C := lat.2.1.1) db
    (z := z) (a := a) (Q := Q) (b := b) ops (quantumPoincareBasis Z φZ).1 (uZ j)
  let jac := @descendedCombinedJacobianEntries 𝔸 τA lat.2.1.1 inferInstance db
    z a Q b ops LX LZ r uX uZ
  let Ψ := D.2.2.1
  let tc := blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω db
  let toCompletion := (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)).toAlgEquiv
  letI : CommRing (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.1
  letI : Algebra ℂ (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.2.1
  let laurCoeff := (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2
  let basisX := (quantumPoincareBasis X φX).1
  let basisXt := (quantumPoincareBasis (X̃) φXt).1
  let basisZ := (quantumPoincareBasis Z φZ).1
  let coordX i f := TensorProduct.lid ℂ 𝔸 (LinearMap.rTensor 𝔸 (basisX.coord i) f)
  let coordXt i f := TensorProduct.lid ℂ 𝔸 (LinearMap.rTensor 𝔸 (basisXt.coord i) f)
  let coordZ i f := TensorProduct.lid ℂ 𝔸 (LinearMap.rTensor 𝔸 (basisZ.coord i) f)
  let sliceCoeff (f : 𝔸) (c : tc.1) mb (zDegree : ℕ) (aDegree : ℤ) : ℂ :=
    laurCoeff zDegree aDegree (coneBulkCoefficient tc.2.2.2 c mb (toCompletion f))
  let auxiliaryFree (f : 𝔸) :=
    ∀ (c : tc.1), ¬ (c.val.2 0 = 0 ∧ c.val.2 1 = 0) →
      ∀ mb m k, sliceCoeff f c mb m k = 0
  let inverseAndCoefficientSupport : Prop :=
    (∀ y, Ψ.symm (Ψ y) = y) ∧ (∀ y, Ψ (Ψ.symm y) = y) ∧
    (∀ row α, auxiliaryFree (jac row (jXt α))) ∧
    (∀ v, auxiliaryFree (FX v)) ∧ (∀ v, auxiliaryFree (FXt v)) ∧
    (∀ v, auxiliaryFree (FZ v)) ∧
    (∀ α l, auxiliaryFree (coordX l (Ψ (basisXt α ⊗ₜ[ℂ] (1 : 𝔸))).1)) ∧
    (∀ α j l, auxiliaryFree (coordZ l ((Ψ (basisXt α ⊗ₜ[ℂ] (1 : 𝔸))).2 j))) ∧
    (∀ l α, auxiliaryFree (coordXt α (Ψ.symm (basisX l ⊗ₜ[ℂ] (1 : 𝔸), 0)))) ∧
    (∀ j l α, auxiliaryFree
      (coordXt α (Ψ.symm (0, Pi.single j (basisZ l ⊗ₜ[ℂ] (1 : 𝔸))))))
  let initialDerivatives : Prop :=
    (∀ k : {k : ℕ // 0 < k},
      (LinearMap.lTensor Hℂ[X] (ops.bulkDerivative k)) uVecX = ∑ l, colsX l k) ∧
    (∀ (j : Fin (r - 1)) (k : {k : ℕ // 0 < k}),
      (LinearMap.lTensor Hℂ[Z] (ops.bulkDerivative k)) (uVecZ j) = ∑ l, colsZ j l k) ∧
    ((∀ (l : Fin (LX + 1)) (k : {k : ℕ // 0 < k}),
        jac (Sum.inl l) k = ops.bulkDerivative k (uX l)) ∧
      (∀ (j : Fin (r - 1)) (l : Fin (LZ + 1)) (k : {k : ℕ // 0 < k}),
        jac (Sum.inr (j, l)) k = ops.bulkDerivative k (uZ j l)))
  inverseAndCoefficientSupport ∧ initialDerivatives


end

end HodgeAtoms
