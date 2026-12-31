module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.stride_conjuncts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.jacobian.betti.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.jacobian.ramified
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.jacobian.entry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.blowup_target_completion_wt_facts

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped BigOperators Classical DirectSum TensorProduct MonObj AlgebraicGeometry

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


attribute [local irreducible] blowupLaurent degreewiseBulkCoordinateCompletion
attribute [local irreducible] AlgCat.instRingObjForgetAlgHomCarrier
attribute [local irreducible] coneBulkZeroRestriction coneBulkCoefficient

include hjXt hpres in
set_option cleanup.letToHave false in
/-- Ramification of the native graded leading matrix followed by the two
constant Betti changes of basis gives the Jacobian of the parameters. -/
theorem iritaniJacobianFromRamification
    (uX : Fin (LX + 1) → 𝔸) (uZ : Fin (r - 1) → Fin (LZ + 1) → 𝔸) :
  ∀ {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (HCat (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (HCat (TopCat.of (ComplexPoint Center[X.over,I])) q))
    (hOneX : ∃ i, bX 0 i = TopCat.singularCohomologyZeroOne (k := ℂ)
      (TopCat.of (ComplexPoint X.over)))
    (hOneZ : ∃ i, bZ 0 i = TopCat.singularCohomologyZeroOne (k := ℂ)
      (TopCat.of (ComplexPoint Center[X.over,I])))
    (nW : ℕ),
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
  letI : TopologicalSpace 𝔸 := τA
  let J (x : 𝔸) (α : Fin (LXt + 1)) : (blowupLaurent ℂ (r : ℤ)).1 :=
    coneBulkZeroRestriction tc.2.2.2 (toCompletion (ops.bulkDerivative (jXt α) x))
  Function.Bijective fun v : Fin (LXt + 1) → (blowupLaurent ℂ (r : ℤ)).1 =>
    ((fun l => ∑ α, J (uX l) α * v α), (fun j l => ∑ α, J (uZ j l) α * v α)) := by
  intro ιX ιZ bX bZ hOneX hOneZ nW tc toCompletion laurCoeff sliceCoeff s stride betti
    K HW iFK iLK iFX iFZ frame one deg hOne hDeg P hP
    bXt hXt iXt compareXt hiXt hcompare fourier parity native energy R V τ ς
    curveIndex hc gen hV0 hsub htau hς bulkIndex exponent mbInSlice coordExponent
    nativeCoeff targetX targetZ hX hZ J
  let : TopologicalSpace 𝔸 := τA
  have hrm := iritaniJacobianRamified X I r hr hcodim g ω
    ℓX hℓX ℓXt hℓXt db gKir hKir LXt φXt jXt hjXt bX bZ hOneX hOneZ nW
    frame one deg hOne hDeg P hP bXt hXt iXt hiXt hcompare V τ ς curveIndex hc hV0 hsub htau hς
  have hwt := blowupTargetCompletion_wt_facts X Z I eZ r hr hcodim g ω N hN
    ℓX hℓX ℓXt hℓXt db AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ τA z a Q b hpres
  let mb (β : K) : ({k // Even (db k)} →₀ ℕ) × Finset {k // Odd (db k)} :=
    if h : Even (db (bulkIndex β)) then (Finsupp.single ⟨bulkIndex β, h⟩ 1, ∅)
    else (0, {⟨bulkIndex β, Nat.not_even_iff_odd.mp h⟩})
  have hjEntry := @iritaniJacobianEntry (if Even (r : ℤ) then -2 else -1)
    (by split <;> norm_num) (blowupLaurent ℂ (r : ℤ)) tc.1 inferInstance
    tc.2.1 tc.2.2.1 hwt.1 db tc.2.2.2 𝔸 τA z a Q b ops hwt.2
    (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)
  have hJ (x : 𝔸) (β : K) (m : ℕ) (n : ℤ) :
      laurCoeff m n (J x (iXt β)) = sliceCoeff x 0 (mb β) m n :=
    hjEntry (bulkIndex β) x m n
  refine hrm.elim fun M hM => ?_
  let row : K → R := Sum.elim τ (fun e => ς e.2.1 ⟨e.1, e.2.2⟩)
  have hm (a β : K) (m : ℕ) (n : ℤ) :
      laurCoeff m n (M a β) = nativeCoeff (row a) 0 (mb β) m n := hM.2 a β m n
  refine iritaniJacobianBetti X Z I eZ r LX φX LXt LZ φZ bX bZ M hM.1 iXt
    (fun l => J (uX l)) (fun j l => J (uZ j l)) ?_ ?_
  · intro β m n
    refine Eq.trans ?_ ((hX 0 (mb β) m n).trans ?_)
    · exact Finset.sum_congr rfl fun l _ => congrArg (fun t : ℂ =>
        t • (quantumPoincareBasis X φX).1 l) (hJ (uX l) β m n)
    · exact Finset.sum_congr rfl fun i _ => congrArg (fun t : ℂ =>
        t • targetX i) (hm (.inl i) β m n).symm
  · intro j β m n
    refine Eq.trans ?_ ((hZ j 0 (mb β) m n).trans ?_)
    · exact Finset.sum_congr rfl fun l _ => congrArg (fun t : ℂ =>
        t • (quantumPoincareBasis Z φZ).1 l) (hJ (uZ j l) β m n)
    · exact Finset.sum_congr rfl fun i _ => congrArg (fun t : ℂ =>
        t • targetZ i) (hm (.inr ⟨i.1,j,i.2⟩) β m n).symm

end

end HodgeAtoms
