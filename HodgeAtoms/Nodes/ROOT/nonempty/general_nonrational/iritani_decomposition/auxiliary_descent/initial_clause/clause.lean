module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.stride_conjuncts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.initial_clause.filtration
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.cone_bulk_zero_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_clause.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.api
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.frame_approximation.reindex_support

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


open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

attribute [local irreducible] blowupTargetCompletion masterCenterNormalData
attribute [local irreducible] fourierInitialConstants coneBulkZeroRestriction coneBulkCoefficient

set_option cleanup.letToHave false in
/-- The origin coefficient bounds imply the filtration conditions, after adding
the geometric Fourier shift in the center unit coordinate. -/
theorem iritaniAuxiliaryInitialClause (h :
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
  ((∀ l m k, k < (s : ℤ) → sliceCoeff (uX l) 0 (0, ∅) m k = 0) ∧
  (∀ j m k, sliceCoeff (uZ j 0) 0 (0, ∅) m k =
    if m = 0 ∧ stride ∣ k then
      if k / stride = -1 then -(((r - 1 : ℕ) : ℂ)) * lambdaPhase r j.val else 0
    else 0))) :
    IritaniInitialClause X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ hg hstruct D := by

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
  have hs (x : 𝔸) (m : ℕ) (k : ℤ) :
      laurCoeff m k (coneBulkZeroRestriction tc.2.2.2 (toCompletion x)) =
        sliceCoeff x 0 (0, ∅) m k := by
    unfold sliceCoeff
    rw [coneBulkCoefficient_zero_eq_zeroRestriction]
  let cn := masterCenterNormalData X I r hr hcodim
  have H := (iritaniInitialClause_iff X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
    grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
    LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective
    hdZ hg hstruct D (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)
    (Int.ofNat_le.mpr hr) cn.2.2.2.2.1 cn.2.2.2.2.2.1).mpr
  letI : SmoothOfRelativeDimension cn.2.2.1 (Center[X.over,I]).hom := cn.2.2.2.1
  letI : T2Space (ComplexPoint Center[X.over,I]) := cn.2.2.2.2.2.2.2.2.1
  letI : SecondCountableTopology (ComplexPoint Center[X.over,I]) := cn.2.2.2.2.2.2.2.2.2.1
  let lam (j : Fin (r - 1)) : (blowupLaurent ℂ (r : ℤ)).1 :=
    (fourierInitialConstants X.over I cn.2.2.1 r j.val hr cn.2.2.2.2.1 cn.2.2.2.2.2.1).1
  have hLam (j : Fin (r - 1)) :
      lam j = (fourierInitialScalars r j.val hr (blowupLaurent ℂ (r : ℤ))).1 :=
    fourierInitialConstants_fst X.over I cn.2.2.1 r j.val hr cn.2.2.2.2.1 cn.2.2.2.2.2.1
  have bound := iritaniInitialFiltration r hr (blowupLaurent ℂ (r : ℤ)) (A := 𝔸)
    (fun x : 𝔸 => coneBulkZeroRestriction tc.2.2.2 (toCompletion x))
    (fun x m k => sliceCoeff x 0 (0, ∅) m k) hs uX (fun j => uZ j 0) lam hLam
    (s : ℤ) ((s : ℤ) / ((r : ℤ) - 1))
  with_reducible exact H (bound h.1 h.2)

end

end HodgeAtoms
