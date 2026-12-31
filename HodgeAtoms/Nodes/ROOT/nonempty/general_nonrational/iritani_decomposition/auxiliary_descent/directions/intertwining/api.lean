module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.stride_conjuncts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.connection_clause
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.connection_clause
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_weights
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_kappa_z
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_kappa_z
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.degree_two_center_specialization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.directions.source
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.directions.pullbacks.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.connection_intertwiner_derivatives
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.v1.sub_z_independent
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison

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
local notation "W[" X "," I "]" => masterBlowup X I
local notation "HCat" => fun (U : TopCat) n =>
  U.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n
local notation "Hℂ[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n

section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] oneCycleGroup
attribute [local irreducible] equivariantCurveLattice laurentQuantumModules

variable (X Z : SmoothProjectiveComplexVariety)
  (I : X.scheme.IdealSheafData)
  [integralCenter : IsIntegral I.subscheme] [smoothCenter : Smooth (I.subschemeι ≫ X.over.hom)]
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
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)

local notation "BasisHomogeneous" =>
  fun (Y : SmoothProjectiveComplexVariety) (L : ℕ)
      (φ : Module.Basis (Fin (L + 1)) ℚ (⨁ n : ℕ,
        Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
      (degrees : Fin (L + 1) → ℕ) =>
    ∀ i, ∃ a, φ i = DirectSum.of _ (degrees i) a

local notation "BasisHasUnit" =>
  fun (Y : SmoothProjectiveComplexVariety) (L : ℕ)
      (φ : Module.Basis (Fin (L + 1)) ℚ (⨁ n : ℕ,
        Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)) =>
    φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over)))

variable
    (grading : ℤ × ZMod 2 → Submodule ℂ (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.1) [gradedRing : GradedRing grading]
    [supercommutative : SupercommutativeAlgebra (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.1 grading]
    (𝒜 : ZMod 2 → Submodule ℂ (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.1) [gradedAlgebra : GradedAlgebra 𝒜]
    (F : ℕ → Ideal (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.1)
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hKir : DegenerationHyperplaneClasses gKir)
    (AX : InvertibleSheaf X.scheme) (hAX : IsAmple X.scheme AX)
    (AXt : InvertibleSheaf (smoothCenterBlowupVariety X I r hr hcodim).scheme) (hAXt : IsAmple (smoothCenterBlowupVariety X I r hr hcodim).scheme AXt)
    (LX : ℕ) (φX : Module.Basis (Fin (LX + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n)))
    (eX : Fin (LX + 1) → ℕ) (hφX : ∀ i, ∃ a : Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) (eX i),
      φX i =
      DirectSum.of (fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n) (eX i) a)
    (hunitX : φX 0 =
      DirectSum.of (fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n) 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint X.over))))
    (jX : Fin (LX + 1) → {a : ℕ // 0 < a}) (hjX : StrictMono jX)
    (hdegreeX : ∀ i, db (jX i) = eX i)
    (LXt : ℕ) (φXt : Module.Basis (Fin (LXt + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over)) n)))
    (eXt : Fin (LXt + 1) → ℕ)
    (hφXt : BasisHomogeneous (smoothCenterBlowupVariety X I r hr hcodim) LXt φXt eXt)
    (hunitXt : BasisHasUnit (smoothCenterBlowupVariety X I r hr hcodim) LXt φXt)
    (jXt : Fin (LXt + 1) → {a : ℕ // 0 < a}) (hjXt : StrictMono jXt)
    (hdegreeXt : ∀ i, db (jXt i) = eXt i)
    (AZ : InvertibleSheaf Z.scheme) (hAZ : IsAmple Z.scheme AZ)
    (LZ : ℕ) (φZ : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
    (eC : Fin (LZ + 1) → ℕ) (hφZ : ∀ i, ∃ a : Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) (eC i),
      φZ i =
      DirectSum.of (fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n) (eC i) a)
    (hunitZ : φZ 0 =
      DirectSum.of (fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n) 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Z.over))))
    (jZ : Fin (LZ + 1) → {a : ℕ // 0 < a}) (hjZ : StrictMono jZ)
    (hdZ : ∀ i, db (jZ i) = eC i)
    (τA : TopologicalSpace (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.1) (z a : (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.1)
    (Q : ↥(equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.1 → (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.1)
    (b : {k : ℕ // 0 < k} → (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.1)
    (hpres : CenterLaurentOperatorsPresented X Z I eZ r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω N hN AZ hAZ LZ φZ eC hφZ hunitZ
      db jZ hjZ.injective hdZ ℓX hℓX ℓXt hℓXt τA z a Q b)
    (ops : @LaurentConeBulkOperators (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.1 _ _ τA
      ↥(equivariantCurveLattice ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g).2.1.1 _ db z a Q b)
    (hb : ∀ k, b k ∈ grading (2 - (db k : ℤ), (db k : ZMod 2)))
    (hg : g = masterDegenerationGeometryStandard gKir)
    (hstruct : IsActualConeBulkStructure (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db).2.2.2
      (((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B))
        (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
          (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db))))
      grading 𝒜 F)

variable (D : @IritaniDecompositionData X Z I integralCenter smoothCenter eZ r hr hcodim g ω N hN
      ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading gradedRing supercommutative 𝒜 gradedAlgebra F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ hg hstruct)


local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

set_option cleanup.letToHave false in
/-- In an auxiliary direction with vanishing Kirwan maps and Laurent weight,
flatness forces the parameter derivatives to vanish and the comparison and
its inverse to commute with differentiation. -/
theorem iritaniAuxiliaryIntertwining
    (sXt : ParameterSubstitutionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
        grading 𝒜 F
        (IsLaurentCoefficientMap.ofBlowup AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
          LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt))
    (hsource : sXt.1.1 = fun α => b (jXt α))
    (hflat : IritaniConnectionClause X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ τA z a Q b hpres ops hb sXt hg hstruct D) :
  letI : ModObj (Grp.X Ttor) W[X.over,I] := gKir.action
  letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W[X.over,I]
  let ΞW : Type :=
    borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2
  let QW := (equivariantCurveLattice ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g).2.1.1
  let χx : QW →+ ℂ := (Int.castAddHom ℂ).comp
    ((Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) 0).comp ((AddMonoidHom.snd _ _).comp QW.subtype))
  let χy : QW →+ ℂ := (Int.castAddHom ℂ).comp
    (((Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) 1) + (Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) 2)).comp
      ((AddMonoidHom.snd _ _).comp QW.subtype))
  let Ψ := D.2.2.1
  let uX : Hℂ[X] ⊗[ℂ] 𝔸 :=
    ∑ i, (quantumPoincareBasis X φX).1 i ⊗ₜ[ℂ] D.1.1.1 i
  let uZ (j : Fin (r - 1)) : Hℂ[Z] ⊗[ℂ] 𝔸 :=
    ∑ i, (quantumPoincareBasis Z φZ).1 i ⊗ₜ[ℂ] (D.2.1 j).1.1 i
  let swapX := TensorProduct.comm ℂ Hℂ[X] 𝔸
  let swapZ := TensorProduct.comm ℂ Hℂ[Z] 𝔸
  let starX (v w : Hℂ[X] ⊗[ℂ] 𝔸) :=
    swapX.symm (D.1.1.2 (swapX v) (swapX w))
  let starZ (j : Fin (r - 1)) (v w : Hℂ[Z] ⊗[ℂ] 𝔸) :=
    swapZ.symm ((D.2.1 j).1.2 (swapZ v) (swapZ w))
  let weights := divisorChild4Weights X I r hr hcodim g gKir
  ∀ ξ : ΞW, ConcreteCategory.hom (kirwanMapX gKir 2) ξ = 0 →
    ConcreteCategory.hom (kirwanMapXTilde hKir 2) ξ = 0 →
    ConcreteCategory.hom (divisorChild4KappaZ X Z I eZ r hr gKir N) ξ = 0 →
    weights.2.2 ξ = 0 →
    weights.2.1 ξ ∈ ({χx, χy} : Set (QW →+ ℂ)) →
    let χ := weights.2.1 ξ
    let d := ops.curveDerivation χ 0
    let dX := LinearMap.lTensor Hℂ[X] d
    let dZ := LinearMap.lTensor Hℂ[Z] d
    let dXt := LinearMap.lTensor Hℂ[X̃] d
    (∀ w, starX (dX uX) w = 0) ∧
    (∀ j w, starZ j (dZ (uZ j)) w = 0) ∧
    dX uX = 0 ∧ (∀ j, dZ (uZ j) = 0) ∧
    (∀ u, Ψ (dXt u) = (dX (Ψ u).1, fun j => dZ ((Ψ u).2 j))) ∧
    (∀ w, Ψ.symm (dX w.1, fun j => dZ (w.2 j)) = dXt (Ψ.symm w)) := by

  intro ΞW QW χx χy Ψ uX uZ swapX swapZ starX starZ weights ξ hx ht hz hw hχ χ d dX dZ dXt
  letI : TopologicalSpace 𝔸 := τA
  have hzX := parameterSubstitution_zEuler_eq_zero X Z I eZ r hr hcodim g ω N hN
    ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ
    τA z a Q b hpres ops D.1
  have hzZ := fun j => parameterSubstitution_zEuler_eq_zero X Z I eZ r hr hcodim g ω N hN
    ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ
    τA z a Q b hpres ops (D.2.1 j)
  refine iritaniConnectionIntertwinerDerivatives X Z I eZ r hr hcodim g ω N hN
    ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir AX hAX AXt hAXt
    LX φX eX hφX hunitX jX hjX hdegreeX LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt
    AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ τA z a Q b ops hg hstruct D hzX hzZ χ hχ ?_
  letI : ModObj (Grp.X Ttor) W[X.over,I] := gKir.action
  letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W[X.over,I]
  let κX (ξ : ΞW) : Hℂ[X] := DirectSum.of _ 2
    ((cochainModelComparison ℂ (TopCat.of (ComplexPoint X.over)) 2).inv.hom
      (ConcreteCategory.hom (kirwanMapX gKir 2) ξ))
  let κXt (ξ : ΞW) : Hℂ[X̃] := DirectSum.of _ 2
    ((cochainModelComparison ℂ (TopCat.of (ComplexPoint Bl[X.over,I])) 2).inv.hom
      (ConcreteCategory.hom (kirwanMapXTilde hKir 2) ξ))
  let κZ (ξ : ΞW) : Hℂ[Z] := DirectSum.of _ 2
    ((cochainModelComparison ℂ (TopCat.of (ComplexPoint Z.over)) 2).inv.hom
      (ConcreteCategory.hom (divisorChild4KappaZ X Z I eZ r hr gKir N) ξ))
  have hkX : κX ξ = 0 :=
    (congrArg (fun y => DirectSum.of (fun n => Singular.Cohomology ℂ
        (TopCat.of (ComplexPoint (X.over))) n) 2
      ((cochainModelComparison ℂ (TopCat.of (ComplexPoint (X.over))) 2).inv.hom y)) hx).trans
      ((congrArg _ (map_zero _)).trans (map_zero _))
  have hkXt : κXt ξ = 0 :=
    (congrArg (fun y => DirectSum.of (fun n => Singular.Cohomology ℂ
        (TopCat.of (ComplexPoint (Bl[X.over,I]))) n) 2
      ((cochainModelComparison ℂ (TopCat.of (ComplexPoint (Bl[X.over,I]))) 2).inv.hom y)) ht).trans
      ((congrArg _ (map_zero _)).trans (map_zero _))
  have hkZ : κZ ξ = 0 :=
    (congrArg (fun y => DirectSum.of (fun n => Singular.Cohomology ℂ
        (TopCat.of (ComplexPoint (Z.over))) n) 2
      ((cochainModelComparison ℂ (TopCat.of (ComplexPoint (Z.over))) 2).inv.hom y)) hz).trans
      ((congrArg _ (map_zero _)).trans (map_zero _))
  let pX := parameterPullbackOperators 𝔸 db ops (quantumPoincareBasis X φX).1
    D.1.1.1 D.1.1.2 κX weights.2.1 weights.2.2
  let pXt := parameterPullbackOperators 𝔸 db ops (quantumPoincareBasis (X̃) φXt).1
    sXt.1.1 sXt.1.2 κXt weights.2.1 weights.2.2
  let pZ (j : Fin (r - 1)) := parameterPullbackOperators 𝔸 db ops (quantumPoincareBasis Z φZ).1
    (D.2.1 j).1.1 (D.2.1 j).1.2 κZ weights.2.1 weights.2.2
  have hsrc := parameterPullbackOperators_curve_source 𝔸 db ops
    (quantumPoincareBasis (X̃) φXt).1 sXt.1.1 sXt.1.2 κXt weights.2.1 weights.2.2
    ξ hkXt hw jXt hsource
  intro f
  have hf : Ψ (pXt.2 ξ f) = (pX.2 ξ (Ψ f).1, fun j => (pZ j).2 ξ ((Ψ f).2 j)) :=
    hflat.2.1 ξ f
  refine (congrArg Ψ (hsrc f).symm).trans (hf.trans (Prod.ext ?_ (funext fun j => ?_)))
  · exact parameterPullbackOperators_curve_of_zero 𝔸 db ops (quantumPoincareBasis X φX).1
      D.1.1.1 D.1.1.2 κX weights.2.1 weights.2.2 ξ hkX hw (Ψ f).1
  · exact parameterPullbackOperators_curve_of_zero 𝔸 db ops (quantumPoincareBasis Z φZ).1
      (D.2.1 j).1.1 (D.2.1 j).1.2 κZ weights.2.1 weights.2.2 ξ hkZ hw ((Ψ f).2 j)

end

end HodgeAtoms
