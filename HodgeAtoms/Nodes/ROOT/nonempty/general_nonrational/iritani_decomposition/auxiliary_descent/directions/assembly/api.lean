module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.stride_conjuncts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.connection_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.xy_free_clause
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.xy_free_clause.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.directions.intertwining.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.directions.weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_weights
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_kappa_z

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.directions.unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.directions.pullbacks.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_kappa_z
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.degree_two_center_specialization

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


local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

set_option cleanup.letToHave false in
/-- The two distinguished divisors give the bare source and target derivatives,
with vanishing parameter corrections and compatible comparison in both directions. -/
theorem iritaniAuxiliaryDirections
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
          Ψ.symm (dX u.1, fun j => dZ (u.2 j)) = dXt (Ψ.symm u))) := by
  have H := iritaniAuxiliaryIntertwining X Z I eZ r hr hcodim g ω N hN
    ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir AX hAX AXt hAXt
    LX φX eX hφX hunitX jX hjX hdegreeX LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt
    AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ τA z a Q b hpres ops hb hg hstruct D sXt hsource hflat
  subst g
  intro ΞW betti compare κX κXt dZ ρZ iZ hfix κZ weights full χ w M
    uX uZ starX starZ pullX pullZ swapX swapZ uVecX uVecZ starUX starUZ
    Wbl actBl core classDBl heqIso classD lam xiRam ρrest atInfinity Ψ unitX unitZ
  have hu : ∃! ξX, atInfinity ξX := iritaniInfinityDirection X I r hr hcodim gKir hKir
  refine ⟨hu, ?_⟩
  intro ξ₀ h₀
  obtain ⟨ξX, hrX, hrZ, hrXt, hX, hY, hcases⟩ := divisorDirections X Z I eZ r hr hcodim gKir hKir
    ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
    LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ
    grading 𝒜 F
  have he : ξ₀ = ξX := hu.unique h₀ ⟨hrX, hrZ, hrXt⟩
  subst ξ₀
  refine ⟨hX, hY, ?_⟩
  intro ξ hξ deriv dx dz dt
  have hor : ξ = ξX ∨ ξ = xiRam := hξ
  have hz := hcases ξ hor
  have hc := iritaniAuxiliaryCharacters X I r hr hcodim (masterDegenerationGeometryStandard gKir)
    gKir ξX xiRam hX hY
  have hd := H ξ hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2.1 hz.2.1 (by
    rcases hor with rfl | rfl
    · exact Or.inl hc.1
    · exact Or.inr hc.2.1)
  have hkX : κX ξ = 0 := (congrArg (compare (TopCat.of (ComplexPoint X.over)))
    hz.2.2.1).trans (map_zero _)
  have hkXt : κXt ξ = 0 := (congrArg (compare (TopCat.of (ComplexPoint Bl[X.over,I])))
    hz.2.2.2.1).trans (map_zero _)
  have hkZ : κZ ξ = 0 := (congrArg (compare (TopCat.of (ComplexPoint Z.over)))
    hz.2.2.2.2.1).trans (map_zero _)
  refine ⟨hkX, hkXt, hkZ, hz.2.1, ?_, ?_, ?_, hd.1, hd.2.1,
    (hd.1 unitX).trans hd.2.2.1.symm,
    fun j => (hd.2.1 j unitZ).trans (hd.2.2.2.1 j).symm, hd.2.2⟩
  · intro u
    have hm := (hz.2.2.2.2.2 τA z a Q b hpres ops).2.2.2.2.2.1 u
    rw [hz.2.1, LinearMap.lTensor_comp_apply] at hm
    exact hm
  · exact parameterPullbackOperators_curve_of_zero (H := Hℂ[X]) (Ξ := ΞW)
      (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim (standardProjectiveLineScalingAction Base)
        (masterDegenerationGeometryStandard gKir) ω ℓX hℓX ℓXt hℓXt db).2.2.2.1 db ops (quantumPoincareBasis X φX).1
      uX starX (fun v => DirectSum.of (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint X.over)) n) 2 (κX v)) χ w ξ
      (by simp only [hkX, map_zero]) hz.2.1
  · intro j
    exact parameterPullbackOperators_curve_of_zero (H := Hℂ[Z]) (Ξ := ΞW)
      (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim (standardProjectiveLineScalingAction Base)
        (masterDegenerationGeometryStandard gKir) ω ℓX hℓX ℓXt hℓXt db).2.2.2.1 db ops (quantumPoincareBasis Z φZ).1
      (uZ j) (starZ j) (fun v => DirectSum.of (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Z.over)) n) 2 (κZ v)) χ w ξ
      (by simp only [hkZ, map_zero]) hz.2.1

end

end HodgeAtoms
