module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.infinity_novikov_kernel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_connection_formulas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.connection_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.homogeneity_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.degree_two_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.jacobian_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterDegenerationGeometryStandard
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
public import TauCeti.RingTheory.NovikovSeries.Functoriality
public import Mathlib.Algebra.BigOperators.Finprod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_weights

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.jacobian_clause.iff.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.jacobian.clause.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.directions.xy_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.initial_clause.clause
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.initial_clause.origin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.stride_conjuncts.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.directions.support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.directions.assembly.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped BigOperators Classical DirectSum TensorProduct MonObj AlgebraicGeometry

set_option linter.unusedSectionVars false

namespace HodgeAtoms

open Nodes.«def».proper_numerical_curve_pushforward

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

set_option cleanup.letToHave false in
/-- The pairing identity for `Psi = D.2.2.1`, and the vanishing identities in the two explicit
auxiliary directions in degree-2 Borel cohomology of `W[X,I]`: the unique infinity direction
`xiX` with `masterBorelRestriction` triple `(-borelLambda X, 0, 0)`, and the ramified divisor
direction `xiRam = lam - classD`, where `lam = (borelLambda W) 2` and `classD` is the Borel
restriction of the equivariant first Chern class of the dual deformation Cartier bundle.
In those directions `kappaX`, `kappaXt`, `kappaZ` and `w` vanish; the blowup and pulled-back
connections reduce to `z` times the curve derivation, with the chain-rule terms
`starUX (dX uVecX)` and `starUZ j (dZ (uVecZ j))` asserted to vanish separately from the
divisor vanishing, together with `dX uVecX = 0` and `dZ (uVecZ j) = 0`; and `Psi`, `Psi.symm`
commute with the tensor-extended derivations. -/
private noncomputable def auxiliaryConnectionDirectionConditions
    : Prop × Prop :=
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
  let weights := divisorChild4Weights X I r hr hcodim g gKir
  let full := weights.1
  let χ := weights.2.1
  let w := weights.2.2
  letI : TopologicalSpace 𝔸 := τA
  let M := laurentQuantumModules X Z I eZ r hr hcodim g gKir hKir ω
    ℓX hℓX hiX ℓXt hℓXt hiXt db AX hAX AXt hAXt
    LX φX eX hφX hunitX jX hjX hdegreeX LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt
    N hN AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ τA z a Q b ops hpres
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
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X.over)
  let Wbl : Over Base := Bl[X.over ⊗ Pline, DeformationCenter[X.over,I]]
  let actBl : ModObj (Grp.X Ttor) Wbl :=
    letI := gKir.action
    letI : IsMonHom (Iso.refl (Grp.X Ttor)).hom := show IsMonHom (𝟙 (Grp.X Ttor)) from inferInstance
    ModObj.ofIso (Iso.refl (Grp.X Ttor)) (masterBlowupIso X.over I)
  letI : ModObj (Grp.X Ttor) Wbl := actBl
  letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint Wbl) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  letI : MulAction ℂˣ (ComplexPoint Wbl) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint Wbl) := complexPoint_continuousSMul Wbl
  let core := topologicalLineBundleOnPoints Wbl
    (gKir.deformationCartier.toInvertibleSheaf.dual).obj
    (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
      (gKir.deformationCartier.toInvertibleSheaf.dual).obj)
  let classDBl : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Wbl) 2 :=
    equivariantFirstChernClass (ComplexPoint Wbl) core.Fiber
      hKir.analyticDivisor.lift hKir.analyticDivisor.lift_one hKir.analyticDivisor.lift_mul
      hKir.analyticDivisor.lift_continuous
  let heqIso : ∀ (t : ℂˣ) (w : ComplexPoint W[X.over,I]),
      Point.continuousMap (masterBlowupIso X.over I).hom (t • w) =
        t • Point.continuousMap (masterBlowupIso X.over I).hom w := by
    intro t w
    change (lift (ClosedPointAction.pointsEquiv.symm t) w ≫ gKir.action.smul) ≫
        (masterBlowupIso X.over I).hom =
      lift (ClosedPointAction.pointsEquiv.symm t) (w ≫ (masterBlowupIso X.over I).hom) ≫
        ((𝟙 (Grp.X Ttor) ⊗ₘ (masterBlowupIso X.over I).inv) ≫ gKir.action.smul ≫ (masterBlowupIso X.over I).hom)
    rw [Category.assoc, ← Category.assoc (lift _ (w ≫ _))]
    congr 1
    rw [lift_map, Category.comp_id, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let classD : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2 :=
    ConcreteCategory.hom
      (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap (masterBlowupIso X.over I).hom) heqIso 2)
      classDBl
  let lam : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2 :=
    (borelLambda (ComplexPoint W[X.over,I]) ℂ) 2
  let xiRam : ΞW := lam - classD
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint Center[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Center[X.over,I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Center[X.over,I])
  letI : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
  let ρrest := masterBorelRestriction (R := ℂ) X.over I gKir
  let atInfinity (ξ : ΞW) : Prop :=
    let u := DirectSum.of (fun k =>
      (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) k : Type)) 2 ξ
    let restriction := ρrest u
    restriction.1 = -borelLambda (ComplexPoint X.over) ℂ ∧
      restriction.2.1 = 0 ∧ restriction.2.2 = 0
  let Ψ := D.2.2.1
  let unitX := (quantumPoincareBasis X φX).1 0 ⊗ₜ[ℂ] (1 : 𝔸)
  let unitZ := (quantumPoincareBasis Z φZ).1 0 ⊗ₜ[ℂ] (1 : 𝔸)
  let directions : Prop :=
    (∃! ξX, atInfinity ξX) ∧
    (∀ ξX, atInfinity ξX →
      (∀ v, full ξX v = (v.2 0 : ℂ)) ∧
      (∀ v, full xiRam v = ((v.2 1 + v.2 2 : ℤ) : ℂ)) ∧
      ∀ ξ ∈ ({ξX, xiRam} : Set ΞW),
        let deriv := ops.curveDerivation (χ ξ) 0
        let dX := LinearMap.lTensor Hℂ[X] deriv
        let dZ := LinearMap.lTensor Hℂ[Z] deriv
        let dXt := LinearMap.lTensor Hℂ[X̃] deriv
        κX ξ = 0 ∧ κXt ξ = 0 ∧ κZ ξ = 0 ∧ w ξ = 0 ∧
        (∀ u, M.2.1.2.2.2.1 ξ u =
          LinearMap.lTensor Hℂ[X̃] (LinearMap.mulLeft ℂ z) (dXt u)) ∧
        (∀ u, pullX.2 ξ u =
          LinearMap.lTensor Hℂ[X] (LinearMap.mulLeft ℂ z) (dX u) + starUX (dX uVecX) u) ∧
        (∀ j u, (pullZ j).2 ξ u =
          LinearMap.lTensor Hℂ[Z] (LinearMap.mulLeft ℂ z) (dZ u) + starUZ j (dZ (uVecZ j)) u) ∧
        (∀ u, starUX (dX uVecX) u = 0) ∧
        (∀ j u, starUZ j (dZ (uVecZ j)) u = 0) ∧
        starUX (dX uVecX) unitX = dX uVecX ∧
        (∀ j, starUZ j (dZ (uVecZ j)) unitZ = dZ (uVecZ j)) ∧
        dX uVecX = 0 ∧ (∀ j, dZ (uVecZ j) = 0) ∧
        (∀ u, Ψ (dXt u) = (dX (Ψ u).1, fun j => dZ ((Ψ u).2 j))) ∧
        (∀ u : (Hℂ[X] ⊗[ℂ] 𝔸) × (Fin (r - 1) → Hℂ[Z] ⊗[ℂ] 𝔸),
          Ψ.symm (dX u.1, fun j => dZ (u.2 j)) = dXt (Ψ.symm u)))
  let pairingIdentity : Prop :=
    ∀ u v,
      M.2.1.2.2.2.2 u v =
        M.1.2.2.2.2 (Ψ u).1 (Ψ v).1 + ∑ j, M.2.2.2.2.2.2 ((Ψ u).2 j) ((Ψ v).2 j)
  ⟨pairingIdentity, directions⟩

set_option cleanup.letToHave false in
/-- Coefficient comparison with the actual normalized Fourier substitution. The quantified
data are finite-slice bases, a Polynomial frame and geometric Fourier parameter, the Kirwan
basis `bXt`, a positive-energy two-sided substitution inverse `V` of the blowup component
`fourier.1`, the composites `tau = fourier.2.1 ∘ V` and `sigma_j = fourier.2.2 j ∘ V`
(written as `NovikovSuperSubstitution` hypotheses), and a coordinate-preserving identification
`curveIndex : tc.1 ≃ native`. Assuming the displayed coefficient equalities for `tau` and each
`sigma_j`, the conclusions are the infinity curve-class support of `uX`, `uZ` (independent of
Laurent support), the Laurent stride support at `z`-degree `0`, and `additionalDescent`,
which the caller instantiates with the explicit conjunction of the second direction
component and the degree-two, initial, Jacobian and XY-free clauses,
`descendedConnectionEquations` and `descendedCoefficientSupport` on `D`. -/
private def IritaniAuxiliaryFourierCoefficientDescent
    (additionalDescent : Prop) : Prop :=
  let uX : Fin (LX + 1) → 𝔸 := D.1.1.1
  let uZ (j : Fin (r - 1)) : Fin (LZ + 1) → 𝔸 := (D.2.1 j).1.1
  let tc := blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω db
  let toCompletion := (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)).toAlgEquiv
  letI : CommRing (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.1
  letI : Algebra ℂ (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.2.1
  let laurCoeff := (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2
  let sliceCoeff (f : 𝔸) (c : tc.1) mb (zDegree : ℕ) (aDegree : ℤ) : ℂ :=
    laurCoeff zDegree aDegree (coneBulkCoefficient tc.2.2.2 c mb (toCompletion f))
  let s := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
  let stride : ℤ := (s : ℤ) / ((r - 1 : ℕ) : ℤ)
  let betti (T : TopCat) (n : ℕ) : HCat T n ≃ₗ[ℂ] Singular.Cohomology ℂ T n :=
    ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
      (bettiHcCochainIso ℂ T)).toLinearEquiv
  letI : ModObj (Grp.X Ttor) W[X.over,I] := gKir.action
  letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W[X.over,I]
  ∀ {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (HCat (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (HCat (TopCat.of (ComplexPoint Center[X.over,I])) q))
    (hOneX : ∃ i, bX 0 i = TopCat.singularCohomologyZeroOne (k := ℂ)
      (TopCat.of (ComplexPoint X.over)))
    (hOneZ : ∃ i, bZ 0 i = TopCat.singularCohomologyZeroOne (k := ℂ)
      (TopCat.of (ComplexPoint Center[X.over,I])))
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
  let nativeCoeff (f : R) (c : tc.1) mb (zDegree : ℕ) (aDegree : ℤ) : ℂ :=
    if mbInSlice mb ∧ zDegree = 0 ∧ stride ∣ aDegree then
      (((f.coeff (curveIndex c)).coeff (coordExponent mb)).coeff (aDegree / stride))
    else 0
  let targetX (i : Σ q, ιX q) : Hℂ[X] :=
    DirectSum.of _ i.1 (betti (TopCat.of (ComplexPoint X.over)) i.1 (bX i.1 i.2))
  let targetZ (i : Σ q, ιZ q) : Hℂ[Z] :=
    DirectSum.of _ i.1 ((Singular.cohomologyMap ℂ i.1
      (TopCat.ofHom (Point.continuousMap eZ.hom)))
      (betti (TopCat.of (ComplexPoint Center[X.over,I])) i.1 (bZ i.1 i.2)))
  (∀ c mb m k,
    (∑ l, sliceCoeff (uX l) c mb m k • (quantumPoincareBasis X φX).1 l) =
      ∑ i, nativeCoeff (τ i) c mb m k • targetX i) →
  (∀ j c mb m k,
    (∑ l, sliceCoeff (uZ j l) c mb m k • (quantumPoincareBasis Z φZ).1 l) =
      ∑ i, nativeCoeff (ς j i) c mb m k • targetZ i) →
  let infinityClasses : Set tc.1 :=
    {c | c.val.2 0 = 0 ∧ c.val.2 1 = 0}
  let supported (u : 𝔸) :=
    ∀ c : tc.1, c ∉ infinityClasses → ∀ mb m k, sliceCoeff u c mb m k = 0
  (∀ l, supported (uX l)) ∧ (∀ j l, supported (uZ j l)) ∧
    (∀ l c mb k, ¬ (s : ℤ) ∣ k → sliceCoeff (uX l) c mb 0 k = 0) ∧
    (∀ j l c mb k, ¬ ((s / (r - 1) : ℕ) : ℤ) ∣ k →
      sliceCoeff (uZ j l) c mb 0 k = 0) ∧ additionalDescent

section
attribute [local irreducible] auxiliaryConnectionDirectionConditions
  IritaniAuxiliaryFourierCoefficientDescent IritaniDecompositionData

set_option cleanup.letToHave false in
/-- The Fourier coefficient descent statement is monotone in its additional conclusion. -/
private theorem IritaniAuxiliaryFourierCoefficientDescent.mono {p p' : Prop} (hi : p → p') (h : @IritaniAuxiliaryFourierCoefficientDescent X Z I integralCenter smoothCenter
    eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
    grading gradedRing supercommutative 𝒜 gradedAlgebra F
    gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
    LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ hg hstruct D
    p) :
  @IritaniAuxiliaryFourierCoefficientDescent X Z I integralCenter smoothCenter
    eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
    grading gradedRing supercommutative 𝒜 gradedAlgebra F
    gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
    LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ hg hstruct D
    p' := by
  delta IritaniAuxiliaryFourierCoefficientDescent at h ⊢
  revert h
  repeat refine forall_imp fun _ => ?_
  exact fun q => ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, hi q.2.2.2.2⟩

/-- The coefficient and connection conditions for the fixed native decomposition. Descent is
to the reduced coefficients in `𝔸`: elements whose `sliceCoeff` coefficients vanish outside
the infinity classes `{c : tc.1 | c.val.2 0 = 0 ∧ c.val.2 1 = 0}`, the image of the
infinity-component curve monoid (`HodgeAtoms.IritaniInfinityNovikovKernel`). It is constituted
by the `supported` conclusions for `uX`, `uZ` and by `descendedCoefficientSupport`
(`auxiliaryFree` for `FX`, `FXt`, `FZ` images, combined Jacobian entries and the entries of
`Psi`, `Psi.symm`), together with `descendedConnectionEquations` for the blowup, X and each
of the `r - 1` center connections (one center branch when `r = 2`). Assuming the pairing
identity `directionConditions.1` and, for a source substitution `sXt` with
`sXt.1.1 = fun α => b (jXt α)`, flatness and homogeneity, the Fourier coefficient statement
holds with `additionalDescent` the explicit conjunction below. -/
private def IritaniAuxiliaryDescentConclusion : Prop :=
  let directionConditions := @auxiliaryConnectionDirectionConditions X Z I
    integralCenter smoothCenter
    eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
    grading gradedRing supercommutative
    𝒜 gradedAlgebra F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
    LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ
    τA z a Q b hpres ops hg hstruct D
  let additionalDescent : Prop :=
    directionConditions.2 ∧
    IritaniDegreeTwoClause X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
        grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ hg hstruct D ∧
    IritaniInitialClause X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
        grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ hg hstruct D ∧
    IritaniJacobianClause X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
        grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ
        τA z a Q b hpres ops hg hstruct D ∧
    IritaniXYFreeClause X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
        grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ
        τA z a Q b hpres ops hg hstruct D ∧
    (descendedConnectionEquations X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F hstruct gKir hKir hg AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ
      τA z a Q b hpres ops D) ∧
    (descendedCoefficientSupport X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F hstruct gKir hKir hg AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ
      τA z a Q b hpres ops D)
  directionConditions.1 →
  ∀ (sXt : ParameterSubstitutionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
        grading 𝒜 F
        (IsLaurentCoefficientMap.ofBlowup AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
          LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt))
    (_hsource : sXt.1.1 = fun α => b (jXt α))
    (_hflat : IritaniConnectionClause X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ τA z a Q b hpres ops hb sXt hg hstruct D)
    (_hdegree : IritaniHomogeneityClause X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ hg hstruct D),
  @IritaniAuxiliaryFourierCoefficientDescent X Z I integralCenter smoothCenter
    eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
    grading gradedRing supercommutative 𝒜 gradedAlgebra F
    gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
    LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ hg hstruct D
    additionalDescent

section
attribute [local irreducible] blowupTargetCompletion blowupLaurent coneBulkCoefficient
attribute [local irreducible] degreewiseBulkCoordinateCompletion
attribute [local irreducible] admissibleParameterPullback smoothCenterBlowupVariety
attribute [local irreducible] HomologicalComplex.homology borelCohomology
attribute [local irreducible] masterCenterNormalData

end

end


end

end HodgeAtoms
