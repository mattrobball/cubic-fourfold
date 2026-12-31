module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_kappa_z
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterDegenerationGeometryStandard
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_degree_two
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.character_components
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.presented_curve_derivation_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj DirectSum TensorProduct BigOperators Classical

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
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Hℂ[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n
local notation "HCat" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] coneBulkCoefficient
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] oneCycleGroup equivariantCurveLattice laurentQuantumModules
attribute [local irreducible] admissibleParameterPullback ParameterSubstitutionData

variable
    (X Z : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ X.over.hom))
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hKir : DegenerationHyperplaneClasses gKir)

local notation "X̃" => smoothCenterBlowupVariety X I r hr hcodim

variable
    (ω : AmpleRealDivisorClass DeformationCenter[X.over,I].blowUp)
    (N : FiniteLocallyFreeSheaf.FixedRank Z.scheme r)
    (hN : Nonempty (N.1.obj ≅ SheafOfModules.dual
      (Scheme.Hom.conormal (eZ.hom.left ≫ I.subschemeι)).obj))
    (ℓX : ((oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
        (Fin 3 → ℤ)) →+ ℝ)
    (hℓX : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) (masterDegenerationGeometryStandard gKir)).2.1.2.1, x ≠ 0 → 0 < ℓX x)
    (hiX : ℓX ∈ @interior _
      (TopologicalSpace.induced (fun f : _ →+ ℝ => (f : _ → ℝ)) inferInstance)
      {f | ∀ c : (equivariantCurveLattice ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) (masterDegenerationGeometryStandard gKir)).2.1.2.1, 0 ≤ f c.val})
    (ℓXt : ((oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
        (Fin 3 → ℤ)) →+ ℝ)
    (hℓXt : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) (masterDegenerationGeometryStandard gKir)).2.1.2.2, x ≠ 0 → 0 < ℓXt x)
    (hiXt : ℓXt ∈ @interior _
      (TopologicalSpace.induced (fun f : _ →+ ℝ => (f : _ → ℝ)) inferInstance)
      {f | ∀ c : (equivariantCurveLattice ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) (masterDegenerationGeometryStandard gKir)).2.1.2.2, 0 ≤ f c.val})
    (db : {a : ℕ // 0 < a} → ℕ)
    (AX : InvertibleSheaf X.scheme) (hAX : IsAmple X.scheme AX)
    (AXt : InvertibleSheaf (smoothCenterBlowupVariety X I r hr hcodim).scheme)
    (hAXt : IsAmple (smoothCenterBlowupVariety X I r hr hcodim).scheme AXt)
    (LX : ℕ) (φX : Module.Basis (Fin (LX + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n)))
    (eX : Fin (LX + 1) → ℕ) (hφX : ∀ i, ∃ a, φX i = DirectSum.of _ (eX i) a)
    (hunitX : φX 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint X.over))))
    (jX : Fin (LX + 1) → {a : ℕ // 0 < a}) (hjX : StrictMono jX)
    (hdegreeX : ∀ i, db (jX i) = eX i)
    (LXt : ℕ) (φXt : Module.Basis (Fin (LXt + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over)) n)))
    (eXt : Fin (LXt + 1) → ℕ) (hφXt : ∀ i, ∃ a, φXt i = DirectSum.of _ (eXt i) a)
    (hunitXt : φXt 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over))))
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

local notation "𝔸" => (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) (masterDegenerationGeometryStandard gKir) ω ℓX hℓX ℓXt hℓXt db).2.2.2.1

set_option cleanup.letToHave false in
/-- The operator clauses of the divisor directions for any degree-two class `ξ` whose Kirwan
images vanish, whose weight on `a` is zero, and whose curve character is its weight and kills the
classes with vanishing second coordinate: the derivation kills `z`, `a` and the bulk variables,
acts on `Q` by the weight, and gives the source and pulled-back target connection formulas. -/
@[blueprint "divisor_directions_clauses"]
theorem divisorDirections_clauses
    (grading : ℤ × ZMod 2 → Submodule ℂ 𝔸) [GradedRing grading]
    [SupercommutativeAlgebra 𝔸 grading]
    (𝒜 : ZMod 2 → Submodule ℂ 𝔸) [GradedAlgebra 𝒜]
    (F : ℕ → Ideal 𝔸) :
    let lat := equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) (masterDegenerationGeometryStandard gKir)
    let W := W[X.over,I]
    let Xt := Bl[X.over,I]
    let C := Z[X.over,I]
    letI : ModObj (Grp.X Ttor) W := gKir.action
    letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
    letI : MulAction ℂˣ (ComplexPoint W) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W
    let Ξ : Type := borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) 2
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint C) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint C))
    letI := trivialTorusAction_continuousSMul (ComplexPoint C)
    letI : MulAction ℂˣ (ComplexPoint Xt) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Xt))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Xt)
    let NX := oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)
    let weights := divisorChild4Weights X I r hr hcodim (masterDegenerationGeometryStandard gKir) gKir
    let weight (ξ : Ξ) : (NX × (Fin 3 → ℤ)) →+ ℂ := weights.1 ξ
    let χ := weights.2.1
    let w := weights.2.2
    let κH := divisorChild4KappaZ X Z I eZ r hr gKir N
    ∀ ξ : Ξ, w ξ = 0 → (∀ c : lat.2.1.1, χ ξ c = weight ξ c.val) →
      (∀ c : lat.2.1.1, c.val.2 = 0 → weight ξ c.val = 0) →
      ConcreteCategory.hom (kirwanMapX gKir 2) ξ = 0 →
      ConcreteCategory.hom (kirwanMapXTilde hKir 2) ξ = 0 →
      ConcreteCategory.hom κH ξ = 0 →
        ∀ (τtop : TopologicalSpace 𝔸) (z a : 𝔸) (Q : lat.2.1.1 → 𝔸) (b : {k : ℕ // 0 < k} → 𝔸)
          (hpres : CenterLaurentOperatorsPresented X Z I eZ r hr hcodim
            (standardProjectiveLineScalingAction Base) (masterDegenerationGeometryStandard gKir) ω N hN AZ hAZ LZ φZ eC hφZ hunitZ
            db jZ hjZ.injective hdZ ℓX hℓX ℓXt hℓXt τtop z a Q b)
          (ops : @LaurentConeBulkOperators 𝔸 _ _ τtop lat.2.1.1 _ db z a Q b),
          letI : TopologicalSpace 𝔸 := τtop
          let D := ops.curveDerivation (χ ξ) (w ξ)
          let M := laurentQuantumModules X Z I eZ r hr hcodim (masterDegenerationGeometryStandard gKir) gKir hKir ω
            ℓX hℓX hiX ℓXt hℓXt hiXt db AX hAX AXt hAXt
            LX φX eX hφX hunitX jX hjX hdegreeX LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt
            N hN AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ τtop z a Q b ops hpres
          D z = 0 ∧ D a = 0 ∧ (∀ i, D (b i) = 0) ∧
          (∀ c, D (Q c) = weight ξ c.val • Q c) ∧
          (∀ c : lat.2.1.1, c.val.2 = 0 → D (Q c) = 0) ∧
          (∀ f : Hℂ[X̃] ⊗[ℂ] 𝔸,
            M.2.1.2.2.2.1 ξ f = (LinearMap.lTensor Hℂ[X̃] (LinearMap.mulLeft ℂ z ∘ₗ D)) f) ∧
          ∀ (hbgrade : ∀ k, b k ∈ grading (2 - (db k : ℤ), (db k : ZMod 2)))
            (sX : ParameterSubstitutionData X Z I eZ r hr hcodim (masterDegenerationGeometryStandard gKir) ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
              grading 𝒜 F
              (IsLaurentCoefficientMap.ofX AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
                LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt))
            (sZ : Fin (r - 1) → ParameterSubstitutionData X Z I eZ r hr hcodim (masterDegenerationGeometryStandard gKir) ω N hN ℓX hℓX hiX
              ℓXt hℓXt hiXt db grading 𝒜 F
              (IsLaurentCoefficientMap.ofCenter AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ)),
            let pull := admissibleParameterPullback X Z I eZ r hr hcodim (masterDegenerationGeometryStandard gKir) ω N hN
              ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir AX hAX AXt hAXt
              LX φX eX hφX hunitX jX hjX.injective hdegreeX LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt
              AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ τtop z a Q b hpres ops hbgrade
            let uX := ParameterSubstitutionData.coordinates X Z I eZ r hr hcodim (masterDegenerationGeometryStandard gKir) ω N hN
              ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F
                (IsLaurentCoefficientMap.ofX AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
                  LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt) sX
            let uZ (j : Fin (r - 1)) := ParameterSubstitutionData.coordinates
              X Z I eZ r hr hcodim (masterDegenerationGeometryStandard gKir) ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F
                (IsLaurentCoefficientMap.ofCenter AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ) (sZ j)
            let starX := ParameterSubstitutionData.evaluatedProduct X Z I eZ r hr hcodim (masterDegenerationGeometryStandard gKir) ω N hN
              ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F
                (IsLaurentCoefficientMap.ofX AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
                  LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt) sX
            let starZ (j : Fin (r - 1)) := ParameterSubstitutionData.evaluatedProduct
              X Z I eZ r hr hcodim (masterDegenerationGeometryStandard gKir) ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F
                (IsLaurentCoefficientMap.ofCenter AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ) (sZ j)
            let swapX := TensorProduct.comm ℂ Hℂ[X] 𝔸
            let swapZ := TensorProduct.comm ℂ Hℂ[Z] 𝔸
            let τvec : Hℂ[X] ⊗[ℂ] 𝔸 := ∑ l, (quantumPoincareBasis X φX).1 l ⊗ₜ[ℂ] uX l
            let ςvec (j : Fin (r - 1)) : Hℂ[Z] ⊗[ℂ] 𝔸 :=
              ∑ l, (quantumPoincareBasis Z φZ).1 l ⊗ₜ[ℂ] uZ j l
            (∀ f : Hℂ[X] ⊗[ℂ] 𝔸,
              (pull.1 sX).2 ξ f =
                (LinearMap.lTensor Hℂ[X] (LinearMap.mulLeft ℂ z ∘ₗ D)) f +
                swapX.symm (starX (swapX ((LinearMap.lTensor Hℂ[X] D) τvec)) (swapX f))) ∧
            (∀ j : Fin (r - 1), ∀ f : Hℂ[Z] ⊗[ℂ] 𝔸,
              (pull.2.2 (sZ j)).2 ξ f =
                (LinearMap.lTensor Hℂ[Z] (LinearMap.mulLeft ℂ z ∘ₗ D)) f +
                swapZ.symm (starZ j (swapZ ((LinearMap.lTensor Hℂ[Z] D) (ςvec j))) (swapZ f))) ∧
            let betti (T : TopCat) (n : ℕ) : HCat T n ≃ₗ[ℂ] Singular.Cohomology ℂ T n :=
              ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
                (bettiHcCochainIso ℂ T)).toLinearEquiv
            let tc := blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
              (standardProjectiveLineScalingAction Base) (masterDegenerationGeometryStandard gKir) ω db
            let toCompletion := (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
              (standardProjectiveLineScalingAction Base) (masterDegenerationGeometryStandard gKir) ω ℓX hℓX ℓXt hℓXt db)).toAlgEquiv
            letI : CommRing (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.1
            letI : Algebra ℂ (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.2.1
            let laurCoeff := (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2
            letI : IsProjective (W[X.over,I]).hom :=
              (masterBlowupStableMapTarget X I).2.2
            letI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫
                (X.over ⊗ Pline).hom) := masterBlowup_blowUpπ_comp_hom_isProper X.over I
            ∀ {ιX ιZ : ℕ → Type}
              (bX : ∀ q, Module.Basis (ιX q) ℂ (HCat (TopCat.of (ComplexPoint X.over)) q))
              (bZ : ∀ q, Module.Basis (ιZ q) ℂ (HCat (TopCat.of (ComplexPoint Z[X.over,I])) q))
              (hOneX : ∃ i, bX 0 i = TopCat.singularCohomologyZeroOne (k := ℂ)
                (TopCat.of (ComplexPoint X.over)))
              (hOneZ : ∃ i, bZ 0 i = TopCat.singularCohomologyZeroOne (k := ℂ)
                (TopCat.of (ComplexPoint Z[X.over,I])))
              (nW : ℕ),
            let K := (Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)
            let HW := BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ
            letI : Module (Polynomial ℂ) HW := Module.compHom HW
              (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
            ∀ [Fintype K] [LinearOrder K] [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
              (frame : Module.Basis (Fin nW) (Polynomial ℂ) HW)
              (one : Fin nW) (deg : Fin nW → ℕ)
              (hOne : frame one = 1) (hDeg : ∀ i k, k ≠ deg i → (frame i) k = 0)
              (P : MasterFourierParameterSpace X I r hr hcodim gKir
                (fun (v : Fin nW ×ₗ ℕ) => 2 - (deg v.1 : ℤ) - 2 * (v.2 : ℤ)))
              (hP : GeometricFourierUnitFactorization X I r hr hcodim gKir nW frame one deg P)
              (bXt : Module.Basis K ℂ (OrdinaryCohomologyRing (ComplexPoint (X̃).over) ℂ))
              (hXt : ∀ i, bXt i = finiteSliceKirwanClasses X I r hr hcodim gKir hKir bX bZ hOneX hOneZ i)
              (iXt : K ≃ Fin (LXt + 1)),
            let compareXt := DirectSum.congrLinearEquiv (betti (TopCat.of (ComplexPoint (X̃).over)))
            StrictMono iXt →
            (∀ i, compareXt (bXt i) = (quantumPoincareBasis (X̃) φXt).1 (iXt i)) →
            let fourier := finiteSliceNormalizedSeries X I r hr hcodim gKir hKir bX bZ hOneX hOneZ
              nW frame one deg hOne hDeg P hP bXt ω
            let parity : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
            let native := (equivariantCurveLattice ℂ X.over I r hr hcodim _ gKir).2.1.1
            let energy := masterEffectiveEnergy X.over I r hr hcodim gKir
              (masterOrdinaryCurveCoord_surjective X.over I r hr hcodim _ gKir) ω
            let R := TauCeti.NovikovSeries
              (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) native energy
            ∀ (V : K → R) (τ : (Σ q, ιX q) → R) (ς : Fin (r - 1) → (Σ q, ιZ q) → R)
              (curveIndex : tc.1 ≃ native),
            (∀ c, (curveIndex c).val = c.val) →
            let gen (i : K) : R := TauCeti.NovikovSeries.single 0
              (TauCeti.SuperMvPowerSeries.X parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) i)
            (∀ i, ((V i).coeff 0).coeff 0 = 0) →
            (∀ i, NovikovSuperSubstitution parity energy V (fourier.1 i) (gen i) ∧
              NovikovSuperSubstitution parity energy fourier.1 (V i) (gen i)) →
            (∀ i, NovikovSuperSubstitution parity energy V (fourier.2.1 i) (τ i)) →
            (∀ j i, NovikovSuperSubstitution parity energy V (fourier.2.2 j i) (ς j i)) →
            let bulkIndex (i : K) := jXt (iXt i)
            let exponent
                (mb : ({k : {a : ℕ // 0 < a} // Even (db k)} →₀ ℕ) ×
                  Finset {k : {a : ℕ // 0 < a} // Odd (db k)})
                (k : {a : ℕ // 0 < a}) : ℕ :=
              if h : Even (db k) then mb.1 ⟨k, h⟩
              else if h' : Odd (db k) then if ⟨k, h'⟩ ∈ mb.2 then 1 else 0 else 0
            let mbInSlice mb := ∀ k, exponent mb k ≠ 0 → k ∈ Set.range bulkIndex
            let coordExponent mb : K →₀ ℕ :=
              Finsupp.onFinset Finset.univ (fun i => exponent mb (bulkIndex i)) (by simp)
            let ramification : ℤ := if Even (r : ℤ) then 1 else 2
            let nativeCoeff (f : R) (c : tc.1) mb (zDegree : ℕ) (aDegree : ℤ) : ℂ :=
              if mbInSlice mb ∧ zDegree = 0 ∧ ramification ∣ aDegree then
                (((f.coeff (curveIndex c)).coeff (coordExponent mb)).coeff (aDegree / ramification))
              else 0
            let sliceCoeff (f : 𝔸) (c : tc.1) mb (zDegree : ℕ) (aDegree : ℤ) : ℂ :=
              laurCoeff zDegree aDegree (coneBulkCoefficient tc.2.2.2 c mb (toCompletion f))
            let targetX (i : Σ q, ιX q) : Hℂ[X] :=
              DirectSum.of _ i.1 (betti (TopCat.of (ComplexPoint X.over)) i.1 (bX i.1 i.2))
            let targetZ (i : Σ q, ιZ q) : Hℂ[Z] :=
              DirectSum.of _ i.1 ((Singular.cohomologyMap ℂ i.1
                (TopCat.ofHom (Point.continuousMap eZ.hom)))
                (betti (TopCat.of (ComplexPoint Z[X.over,I])) i.1 (bZ i.1 i.2)))
            (∀ c mb m k,
              (∑ l, sliceCoeff (uX l) c mb m k • (quantumPoincareBasis X φX).1 l) =
                ∑ i, nativeCoeff (τ i) c mb m k • targetX i) →
            (∀ j c mb m k,
              (∑ l, sliceCoeff (uZ j l) c mb m k • (quantumPoincareBasis Z φZ).1 l) =
                ∑ i, nativeCoeff (ς j i) c mb m k • targetZ i) →
            (∀ c mb m k,
              (∑ l, sliceCoeff (D (uX l)) c mb m k • (quantumPoincareBasis X φX).1 l) =
                ∑ i, (weight ξ c.val * nativeCoeff (τ i) c mb m k) • targetX i) ∧
            (∀ j c mb m k,
              (∑ l, sliceCoeff (D (uZ j l)) c mb m k • (quantumPoincareBasis Z φZ).1 l) =
                ∑ i, (weight ξ c.val * nativeCoeff (ς j i) c mb m k) • targetZ i)  := by
  intro lat W Xt C Ξ NX weights weight χ w κH ξ hwξ hχdef hkill hκXξ' hκXtξ' hκHξ'
    τtop z a Q b hpres ops D M
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ops.curveDerivation_z _ _
  · show ops.curveDerivation (χ ξ) (w ξ) a = 0
    rw [ops.curveDerivation_a, hwξ, zero_smul]
  · intro i
    exact ops.curveDerivation_b _ _ i
  · intro c
    show ops.curveDerivation (χ ξ) (w ξ) (Q c) = weight ξ c.val • Q c
    rw [ops.curveDerivation_Q, hχdef c]
  · intro c hc
    show ops.curveDerivation (χ ξ) (w ξ) (Q c) = 0
    rw [ops.curveDerivation_Q, hχdef c, hkill c hc, zero_smul]
  · intro f
    exact divisorDirections_child3 (X := X) (Z := Z) (I := I) (eZ := eZ) (r := r)
        (hr := hr) (hcodim := hcodim) (g := masterDegenerationGeometryStandard gKir)
        (ω := ω) (N := N) (hN := hN) (ℓX := ℓX) (hℓX := hℓX) (hiX := hiX)
        (ℓXt := ℓXt) (hℓXt := hℓXt) (hiXt := hiXt) (db := db) (gKir := gKir) (hKir := hKir)
        (AX := AX) (hAX := hAX) (AXt := AXt) (hAXt := hAXt) (LX := LX) (φX := φX)
        (eX := eX) (hφX := hφX) (hunitX := hunitX) (jX := jX) (hjX := hjX)
        (hdegreeX := hdegreeX) (LXt := LXt) (φXt := φXt) (eXt := eXt) (hφXt := hφXt)
        (hunitXt := hunitXt) (jXt := jXt) (hjXt := hjXt) (hdegreeXt := hdegreeXt)
        (AZ := AZ) (hAZ := hAZ) (LZ := LZ) (φZ := φZ) (eC := eC) (hφZ := hφZ)
        (hunitZ := hunitZ) (jZ := jZ) (hjZ := hjZ) (hdZ := hdZ)
        τtop z a Q b hpres ops ξ hκXtξ' f
  · intro hbgrade sX sZ pull uX uZ starX starZ swapX swapZ τvec ςvec
    have hpull := divisorDirections_child4 (X := X) (Z := Z) (I := I) (eZ := eZ) (r := r)
      (hr := hr) (hcodim := hcodim) (g := masterDegenerationGeometryStandard gKir)
      (ω := ω) (N := N) (hN := hN) (ℓX := ℓX) (hℓX := hℓX) (hiX := hiX)
      (ℓXt := ℓXt) (hℓXt := hℓXt) (hiXt := hiXt) (db := db) (gKir := gKir) (hKir := hKir)
      (AX := AX) (hAX := hAX) (AXt := AXt) (hAXt := hAXt) (LX := LX) (φX := φX)
      (eX := eX) (hφX := hφX) (hunitX := hunitX) (jX := jX) (hjX := hjX)
      (hdegreeX := hdegreeX) (LXt := LXt) (φXt := φXt) (eXt := eXt) (hφXt := hφXt)
      (hunitXt := hunitXt) (jXt := jXt) (hjXt := hjXt) (hdegreeXt := hdegreeXt)
      (AZ := AZ) (hAZ := hAZ) (LZ := LZ) (φZ := φZ) (eC := eC) (hφZ := hφZ)
      (hunitZ := hunitZ) (jZ := jZ) (hjZ := hjZ) (hdZ := hdZ)
      grading 𝒜 F τtop z a Q b hpres ops hbgrade sX sZ ξ hκXξ' hκHξ'
    refine ⟨?_, ?_, ?_⟩
    · intro f
      exact hpull.1 f
    · intro j f
      exact hpull.2 j f
    · intro betti tc toCompletion laurCoeff ιX ιZ bX bZ hOneX hOneZ nW K HW _ _ _ _
        frame one deg hOne hDeg P hP bXt hXt iXt compareXt hStrict hCompare fourier
        parity native energy R V τv ςv curveIndex hcurveIndex gen hV0 hsubV hsubτv
        hsubςv bulkIndex exponent mbInSlice coordExponent ramification nativeCoeff
        sliceCoeff targetX targetZ huX huZ
      have hsliceD : ∀ (f : 𝔸) (c : tc.1)
          (mb : ({k : {a : ℕ // 0 < a} // Even (db k)} →₀ ℕ) ×
            Finset {k : {a : ℕ // 0 < a} // Odd (db k)}) (m : ℕ) (k : ℤ),
          sliceCoeff (D f) c mb m k = weight ξ c.val * sliceCoeff f c mb m k := by
        intro f c mb m k
        have hcoef := centerLaurentPresented_coneBulkCoefficient_curveDerivation X Z I eZ r hr
          hcodim (masterDegenerationGeometryStandard gKir) ω N hN AZ hAZ LZ φZ eC hφZ hunitZ
          db jZ hjZ hdZ ℓX hℓX ℓXt hℓXt τtop z a Q b hpres ops (χ ξ) c mb f
        have hDf : D f = ops.curveDerivation (χ ξ) 0 f := by
          show ops.curveDerivation (χ ξ) (w ξ) f = _
          rw [hwξ]
        have hχc : χ ξ c = weight ξ c.val := hχdef c
        show laurCoeff m k (coneBulkCoefficient tc.2.2.2 c mb (toCompletion (D f))) =
          weight ξ c.val * laurCoeff m k (coneBulkCoefficient tc.2.2.2 c mb (toCompletion f))
        rw [hDf, ← hχc, ← smul_eq_mul, ← map_smul]
        exact congrArg (laurCoeff m k) hcoef
      constructor
      · intro c mb m k
        calc (∑ l, sliceCoeff (D (uX l)) c mb m k • (quantumPoincareBasis X φX).1 l)
            = ∑ l, (weight ξ c.val * sliceCoeff (uX l) c mb m k) •
                (quantumPoincareBasis X φX).1 l := by
              apply Finset.sum_congr rfl
              intro l _
              rw [hsliceD]
          _ = weight ξ c.val •
              ∑ l, sliceCoeff (uX l) c mb m k • (quantumPoincareBasis X φX).1 l := by
              rw [Finset.smul_sum]
              apply Finset.sum_congr rfl
              intro l _
              rw [mul_smul]
          _ = weight ξ c.val • ∑ i, nativeCoeff (τv i) c mb m k • targetX i := by
              rw [huX c mb m k]
          _ = ∑ i, (weight ξ c.val * nativeCoeff (τv i) c mb m k) • targetX i := by
              rw [Finset.smul_sum]
              apply Finset.sum_congr rfl
              intro i _
              rw [mul_smul]
      · intro j c mb m k
        calc (∑ l, sliceCoeff (D (uZ j l)) c mb m k • (quantumPoincareBasis Z φZ).1 l)
            = ∑ l, (weight ξ c.val * sliceCoeff (uZ j l) c mb m k) •
                (quantumPoincareBasis Z φZ).1 l := by
              apply Finset.sum_congr rfl
              intro l _
              rw [hsliceD]
          _ = weight ξ c.val •
              ∑ l, sliceCoeff (uZ j l) c mb m k • (quantumPoincareBasis Z φZ).1 l := by
              rw [Finset.smul_sum]
              apply Finset.sum_congr rfl
              intro l _
              rw [mul_smul]
          _ = weight ξ c.val • ∑ i, nativeCoeff (ςv j i) c mb m k • targetZ i := by
              rw [huZ j c mb m k]
          _ = ∑ i, (weight ξ c.val * nativeCoeff (ςv j i) c mb m k) • targetZ i := by
              rw [Finset.smul_sum]
              apply Finset.sum_congr rfl
              intro i _
              rw [mul_smul]

end HodgeAtoms
