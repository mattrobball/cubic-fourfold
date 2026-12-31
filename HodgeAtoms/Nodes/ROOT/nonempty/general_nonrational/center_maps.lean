module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.connection_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.homogeneity_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.degree_two_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image
public import TauCeti.RingTheory.NovikovSeries.TopologicalRing
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.RingTheory.LaurentSeries
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.cone_bulk_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.degree_zero_novikov_constant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.target_completion_degree_even
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.substitution_character
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.degreewise_component_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.laurent_coefficient_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.support_divisibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.degree_two_clause.api
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
public import Hironaka.Algebra.Local.PowerSeriesRegular
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Normal
public import Mathlib.RingTheory.PowerSeries.Ideal

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MvPowerSeries.WithPiTopology
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry BigOperators
open HodgeAtoms.TwistInvariance

namespace HodgeAtoms

open BlowupCoefficientRings CurveEnergyAndConeFiltrations
open TauCeti.AlgebraicGeometry.Chow (cyclesOfDimension cycleClass mem_cyclesOfDimension_iff mem_pointsOfDimension)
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

section

attribute [local irreducible] blowupTargetCompletion blowupLaurent coneBulkCoefficient
attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] admissibleParameterPullback smoothCenterBlowupVariety
attribute [local irreducible] equivariantCurveLattice laurentQuantumModules

variable (Y Z : SmoothProjectiveComplexVariety)
  (I : Y.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ Y.over.hom)]
  (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ Y.over.hom))
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry Y.over I)
  (ω : AmpleRealDivisorClass DeformationCenter[Y.over,I].blowUp)
  (NZ : FiniteLocallyFreeSheaf.FixedRank Z.scheme r)
  (hNZ : Nonempty (NZ.1.obj ≅ SheafOfModules.dual
    (Scheme.Hom.conormal (eZ.hom.left ≫ I.subschemeι)).obj))
  (ℓY : ((oneCycleGroup Y.over.left ⧸
    (⨅ L : InvertibleSheaf Y.over.left, (oneCyclePairing Y.over.hom L).ker)) ×
      (Fin 3 → ℤ)) →+ ℝ)
  (hℓY : ∀ x ∈ (equivariantCurveLattice ℂ Y.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g).2.1.2.1, x ≠ 0 → 0 < ℓY x)
  (hiY : ℓY ∈ @interior _
    (TopologicalSpace.induced (fun f : _ →+ ℝ => (f : _ → ℝ)) inferInstance)
    {f | ∀ c : (equivariantCurveLattice ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.2.1, 0 ≤ f c.val})
  (ℓYt : ((oneCycleGroup Y.over.left ⧸
    (⨅ L : InvertibleSheaf Y.over.left, (oneCyclePairing Y.over.hom L).ker)) ×
      (Fin 3 → ℤ)) →+ ℝ)
  (hℓYt : ∀ x ∈ (equivariantCurveLattice ℂ Y.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g).2.1.2.2, x ≠ 0 → 0 < ℓYt x)
  (hiYt : ℓYt ∈ @interior _
    (TopologicalSpace.induced (fun f : _ →+ ℝ => (f : _ → ℝ)) inferInstance)
    {f | ∀ c : (equivariantCurveLattice ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.2.2, 0 ≤ f c.val})
  (db : {a : ℕ // 0 < a} → ℕ)

local notation "𝔸" => (blowupCoefficientRings (K := ℂ) ℂ Y.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db).2.2.2.1

local notation "Ỹ" => smoothCenterBlowupVariety Y I r hr hcodim

set_option cleanup.letToHave false in
/-- For a smooth connected projective complex variety `Y` with smooth connected closed center
`Z ⊂ Y` of codimension `r ≥ 2`, and any Hodge-fixed Iritani decomposition data `(τ, ς_0, …, ς_{r-2}, Ψ)`,
the center coefficient substitution maps `ψ_{Z,j} : C_Z → S` (`0 ≤ j ≤ r - 2`) sending
`∑_δ Q_Z^δ p_δ(x_Z)` to
`∑_δ Q^{i_*δ} 𝔮^{-ρ·δ/(r-1)} p_δ(ς_j^0(t̃_H), ς_j^{m_Z+1}(t̃_H), …, ς_j^{s_Z}(t̃_H)) exp(∑_{i=1}^{m_Z} ς_j^i(t̃_H)(ψ_i·δ))`
use the Novikov images of the actual center coordinates. In the Laurent variable
`T = 𝔮^(-1/N)` these images have exponents in `(N/(r-1))ℤ`, and the center monomial has
exponent `(N/(r-1)) · ρ(δ)`. The substitutions
are well-defined ring homomorphisms `C_Z → S`, and each pushforward fiber
`{δ ∈ M_Z | i_*δ = β}` is finite. No injectivity is asserted. -/
@[blueprint "ROOT.nonempty.general_nonrational.center_maps"]
theorem centerMaps
    (grading : ℤ × ZMod 2 → Submodule ℂ 𝔸) [GradedRing grading]
    [SupercommutativeAlgebra 𝔸 grading]
    (𝒜 : ZMod 2 → Submodule ℂ 𝔸) [GradedAlgebra 𝒜]
    (F : ℕ → Ideal 𝔸)
    (gKir : degenerationGeometry Y.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hKir : DegenerationHyperplaneClasses gKir)
    (hg : g = masterDegenerationGeometryStandard gKir)
    (AY : InvertibleSheaf Y.scheme) (hAY : IsAmple Y.scheme AY)
    (AYt : InvertibleSheaf (Ỹ).scheme) (hAYt : IsAmple (Ỹ).scheme AYt)
    (LY : ℕ) (φY : Module.Basis (Fin (LY + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)))
    (eY : Fin (LY + 1) → ℕ) (hφY : ∀ i, ∃ a, φY i = DirectSum.of _ (eY i) a)
    (hunitY : φY 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Y.over))))
    (jY : Fin (LY + 1) → {a : ℕ // 0 < a}) (hjY : Function.Injective jY)
    (hdegreeY : ∀ i, db (jY i) = eY i)
    (LYt : ℕ) (φYt : Module.Basis (Fin (LYt + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint (Ỹ).over)) n)))
    (eYt : Fin (LYt + 1) → ℕ) (hφYt : ∀ i, ∃ a, φYt i = DirectSum.of _ (eYt i) a)
    (hunitYt : φYt 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint (Ỹ).over))))
    (jYt : Fin (LYt + 1) → {a : ℕ // 0 < a}) (hjYt : Function.Injective jYt)
    (hdegreeYt : ∀ i, db (jYt i) = eYt i)
    (AZ : InvertibleSheaf Z.scheme) (hAZ : IsAmple Z.scheme AZ)
    (LZ : ℕ) (φZ : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
    (eC : Fin (LZ + 1) → ℕ) (hφZ : ∀ i, ∃ a, φZ i = DirectSum.of _ (eC i) a)
    (hunitZ : φZ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Z.over))))
    (jZ : Fin (LZ + 1) → {a : ℕ // 0 < a}) (hjZ : Function.Injective jZ)
    (hdZ : ∀ i, db (jZ i) = eC i)
    (τA : TopologicalSpace 𝔸) (z a : 𝔸)
    (Q : (equivariantCurveLattice ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.1 → 𝔸)
    (b : {k : ℕ // 0 < k} → 𝔸)
    (hpres : CenterLaurentOperatorsPresented Y Z I eZ r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω NZ hNZ AZ hAZ LZ φZ eC hφZ hunitZ
      db jZ hjZ hdZ ℓY hℓY ℓYt hℓYt τA z a Q b)
    (ops : @LaurentConeBulkOperators 𝔸 _ _ τA _ _ db z a Q b)
    (hb : ∀ k, b k ∈ grading (2 - (db k : ℤ), (db k : ZMod 2)))
    (n : ℕ) (hn : SmoothOfRelativeDimension n Y.over.hom)
    (hnZ : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ Y.over.hom))
    (hrn : r ≤ n)
    (hstruct : IsActualConeBulkStructure (blowupTargetCompletion (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db).2.2.2
      (((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B)) (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db))))
      grading 𝒜 F)
    (sYt : ParameterSubstitutionData Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db
        grading 𝒜 F
        (IsLaurentCoefficientMap.ofBlowup AY hAY AYt hAYt LY φY eY hφY hunitY jY hjY hdegreeY
          LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt))
    (D : IritaniDecompositionData Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db
      grading 𝒜 F gKir hKir AY hAY AYt hAYt LY φY eY hφY hunitY jY hjY hdegreeY
      LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ hg hstruct)
    (hcoords : sYt.1.1 = (fun α => b (jYt α)))
    (hconn : IritaniConnectionClause Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F gKir hKir AY hAY AYt hAYt LY φY eY hφY hunitY jY hjY hdegreeY
      LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ τA z a Q b hpres ops hb sYt hg hstruct D)
    (hhom : IritaniHomogeneityClause Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F gKir hKir AY hAY AYt hAYt LY φY eY hφY hunitY jY hjY hdegreeY
      LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ hg hstruct D)
    (hDeg : IritaniDegreeTwoClause Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F gKir hKir AY hAY AYt hAYt LY φY eY hφY hunitY jY hjY hdegreeY
      LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ hg hstruct D)
    (hinit : IritaniInitialClause Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F gKir hKir AY hAY AYt hAYt LY φY eY hφY hunitY jY hjY hdegreeY
      LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ hg hstruct D)
    (hjac : IritaniJacobianClause Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F gKir hKir AY hAY AYt hAYt LY φY eY hφY hunitY jY hjY hdegreeY
      LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ τA z a Q b hpres ops hg hstruct D)
    (hequiv : IritaniHodgeEquivariance Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F gKir hKir AY hAY AYt hAYt LY φY eY hφY hunitY jY hjY hdegreeY
      LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ τA z a Q b ops n hn hnZ hrn hg hstruct D)
    (SYt : Finset (Fin (LYt + 1))) (SZ : Finset (Fin (LZ + 1)))
    (hSYt : IsHodgeAdaptedBasis Ỹ φYt SYt) (hSZ : IsHodgeAdaptedBasis Z φZ SZ)
    (mZ sZ : ℕ) (hmZ : mZ ≤ sZ)
    (kZ : {i : Fin (sZ + 1) // mZ < i.val} → ℕ) (hkZ : ∀ i, 2 ≤ kZ i)
    (eSZ : Fin (sZ + 1) ≃ SZ)
    (heSZ0 : (eSZ 0 : Fin (LZ + 1)) = 0)
    (heSZdiv : ∀ i : Fin mZ, eC (eSZ ⟨i.val + 1, by omega⟩) = 2)
    (heSZhigh : ∀ i : {i : Fin (sZ + 1) // mZ < i.val}, eC (eSZ i.1) = 2 * kZ i)
    {σt : Type} [Fintype σt] (eSYt : σt ≃ SYt)
    (N : ℕ) (hN : 0 < N)
    (hdiv : (if Even r then r - 1 else 2 * (r - 1)) ∣ N) :
    letI : Z.scheme.Over Base := OverClass.ofHom Z.structureMap
    letI : IsProper (Z.scheme ↘ Base) := show IsProper Z.structureMap from inferInstance
    letI : SmoothOfRelativeDimension (n - r) (Z.scheme ↘ Base) := by
      change SmoothOfRelativeDimension (n - r) Z.over.hom
      have hi : eZ.hom.left ≫ (I.subschemeι ≫ Y.over.hom) = Z.over.hom := Over.w eZ.hom
      rw [← hi]
      simpa only [Nat.zero_add] using
        (smoothOfRelativeDimension_comp (n := 0) (m := n - r) (f := eZ.hom.left)
          (g := I.subschemeι ≫ Y.over.hom) (hg := hnZ))
    letI : IsLocallyNoetherian Z.over.left := LocallyOfFiniteType.isLocallyNoetherian Z.over.hom
    letI : LocallyOfFiniteType (Z.over.left ↘ Base) :=
      show LocallyOfFiniteType Z.structureMap from inferInstance
    letI : SecondCountableTopology (ComplexPoint Z.over) :=
      ComplexPoint.secondCountableTopology Z.over
    letI : T2Space (ComplexPoint Z.over) := inferInstance
    let i : Z.scheme ⟶ Y.scheme := eZ.hom.left ≫ I.subschemeι
    letI : IsClosedImmersion i := by dsimp only [i]; infer_instance
    let hi : i ≫ Y.structureMap = Z.structureMap := by
      rw [Category.assoc]
      exact Over.w eZ.hom
    let MY := ↥(effectiveNumericalCurveClasses Y.structureMap)
    let MZ := ↥(effectiveNumericalCurveClasses Z.structureMap)
    let energyY := energyOnEffectiveNumericalClasses Y.structureMap AY
    let pushZ : MZ →+ MY := numericalInclusionPushforward (Z := Z) (Y := Y) i hi
    let ρ : MZ →+ ℤ := (degreeOnNumericalQuotient Z.over.hom
      ((FiniteLocallyFreeSheaf.determinant Z.scheme r).obj NZ)).comp
      (effectiveNumericalCurveClasses Z.over.hom).subtype
    let K := LaurentSeries ℂ
    letI : Field K := inferInstanceAs (Field (LaurentSeries ℂ))
    letI : Algebra ℂ K := inferInstanceAs (Algebra ℂ (LaurentSeries ℂ))
    letI : CharZero K :=
      charZero_of_injective_algebraMap (algebraMap ℂ (LaurentSeries ℂ)).injective
    let B := TauCeti.NovikovSeries K MY energyY
    letI : CommRing B := TauCeti.NovikovSeries.instCommRing
    letI : Algebra ℂ B := TauCeti.NovikovSeries.instAlgebra
    let S := MvPowerSeries σt B
    letI : CommRing S := MvPowerSeries.instCommRing
    let IZ := Option {i : Fin (sZ + 1) // mZ < i.val}
    let ringsZ := coefficientRings (F := ℂ) Z.scheme (n - r) AZ hAZ ℂ mZ sZ hmZ kZ hkZ
    let CZ := ↥ringsZ.polynomial
    letI := (blowupLaurent ℂ (r : ℤ)).2.1
    letI := (blowupLaurent ℂ (r : ℤ)).2.2.1
    let tc := blowupTargetCompletion (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db
    let e : 𝔸 ≃ₐ[ℂ] coneBulkCompletedAlgebra tc.2.2.2 := (fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B)) (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db))
    let lc : ℤ → (blowupLaurent ℂ (r : ℤ)).1 →ₗ[ℂ] ℂ :=
      fun k => (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 0 k
    let 𝔰 : ℕ := if Even r then r - 1 else 2 * (r - 1)
    let m₀ : ℕ := N / 𝔰
    let embY : MY →+
        ((oneCycleGroup Y.over.left ⧸
          (⨅ L : InvertibleSheaf Y.over.left, (oneCyclePairing Y.over.hom L).ker)) ×
            (Fin 3 → ℤ)) :=
      (AddMonoidHom.inl _ (Fin 3 → ℤ)).comp (effectiveNumericalCurveClasses Y.over.hom).subtype
    let hb : σt → {a : ℕ // 0 < a} := fun H => jYt (eSYt H).1
    let TZ := TopCat.of (ComplexPoint Z.over)
    let divisorClass (k : Fin mZ) := rationalToComplexCohomology TZ 2
      ((cochainModelComparison ℚ TZ 2).hom ((φZ (eSZ ⟨k.val + 1, by omega⟩)) 2))
    let chow := (cycleClass (X := Z.scheme) (k := 1)).comp
      (AddSubgroup.inclusion (show oneCycleGroup Z.scheme ≤ cyclesOfDimension Z.scheme 1 from
        fun _ h => mem_cyclesOfDimension_iff.mpr
          (fun x hx => mem_pointsOfDimension.mpr ⟨1, h x hx, rfl⟩)))
    let curveClass := (projectiveCycleClass Z.over 1).toAddMonoidHom.comp
      ((TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom.comp chow)
    (∀ β : MY, {δ : MZ | pushZ δ = β}.Finite) ∧
    ∃ (heven : ∀ H : σt, Even (db (hb H)))
      (ς : Fin (r - 1) → Fin (sZ + 1) → S)
      (c : Fin (r - 1) → Fin mZ → ℂ)
      (pairingZ : Fin mZ → MZ →+ ℂ)
      (ψ : Fin (r - 1) → (CZ →+* S)),
      (∀ k (δ : MZ) (u : oneCycleGroup Z.scheme),
        QuotientAddGroup.mk' (⨅ L, (oneCyclePairing Z.structureMap L).ker) u = δ.val →
          pairingZ k δ = mixedKroneckerPairing ℂ TZ 2 (divisorClass k) (curveClass u)) ∧
      (∀ j l, IsNovikovImage tc.2.2.2 lc m₀ embY energyY hb heven
        (e ((D.2.1 j).1.1 (eSZ l).1)) (ς j l)) ∧
      (∀ j l (J : σt →₀ ℕ) (β : MY) (t : ℤ), ¬ ((N / (r - 1) : ℕ) : ℤ) ∣ t →
        ((MvPowerSeries.coeff J (ς j l)).coeff β).coeff t = 0) ∧
      (∀ j k, (MvPowerSeries.coeff (0 : σt →₀ ℕ)
          (ς j ⟨k.val + 1, by omega⟩)).coeff 0 = algebraMap ℂ K (c j k)) ∧
      ∀ (j : Fin (r - 1)) (f : CZ) (p : MZ → MvPolynomial IZ ℂ),
        (∀ δ, MvPolynomial.coeToMvPowerSeries.ringHom (p δ) = f.1.coeff δ) →
        ∀ (J : σt →₀ ℕ) (βY : MY),
        let xVal : IZ → S := Option.elim' (ς j 0) (fun idx => ς j idx.1)
        let a (δ : MZ) : S :=
          ∑ k : Fin mZ, ς j ⟨k.val + 1, by omega⟩ *
            MvPowerSeries.C (σ := σt) (R := B) (algebraMap ℂ B (pairingZ k δ))
        let a₀ (δ : MZ) : ℂ := ∑ k : Fin mZ, c j k * pairingZ k δ
        let χ (δ : MZ) : S :=
          MvPowerSeries.C (σ := σt) (R := B) (algebraMap ℂ B (Complex.exp (a₀ δ))) *
            NormedSpace.exp (a δ - MvPowerSeries.C (σ := σt) (R := B) (algebraMap ℂ B (a₀ δ)))
        let term (δ : MZ) : S :=
          MvPowerSeries.C (σ := σt) (R := B) (TauCeti.NovikovSeries.single (pushZ δ)
            (HahnSeries.single (((N / (r - 1) : ℕ) : ℤ) * ρ δ) (1 : ℂ))) *
            MvPolynomial.eval₂ ((MvPowerSeries.C (σ := σt) (R := B)).comp (algebraMap ℂ B))
              xVal (p δ) * χ δ
        {δ : MZ | (MvPowerSeries.coeff J (term δ)).coeff βY ≠ 0}.Finite ∧
          (MvPowerSeries.coeff J (ψ j f)).coeff βY =
            ∑ᶠ δ : MZ, (MvPowerSeries.coeff J (term δ)).coeff βY := by
  classical
  letI : Z.scheme.Over Base := OverClass.ofHom Z.structureMap
  letI : IsProper (Z.scheme ↘ Base) := show IsProper Z.structureMap from inferInstance
  letI : SmoothOfRelativeDimension (n - r) (Z.scheme ↘ Base) := by
    change SmoothOfRelativeDimension (n - r) Z.over.hom
    have hi' : eZ.hom.left ≫ (I.subschemeι ≫ Y.over.hom) = Z.over.hom := Over.w eZ.hom
    rw [← hi']
    simpa only [Nat.zero_add] using
      (smoothOfRelativeDimension_comp (n := 0) (m := n - r) (f := eZ.hom.left)
        (g := I.subschemeι ≫ Y.over.hom) (hg := hnZ))
  letI : IsLocallyNoetherian Z.over.left := LocallyOfFiniteType.isLocallyNoetherian Z.over.hom
  letI : LocallyOfFiniteType (Z.over.left ↘ Base) :=
    show LocallyOfFiniteType Z.structureMap from inferInstance
  letI : SecondCountableTopology (ComplexPoint Z.over) :=
    ComplexPoint.secondCountableTopology Z.over
  letI : T2Space (ComplexPoint Z.over) := inferInstance
  letI : SmoothOfRelativeDimension n Y.over.hom := hn
  letI : SecondCountableTopology (ComplexPoint Y.over) := ComplexPoint.secondCountableTopology Y.over
  letI : T2Space (ComplexPoint Y.over) := inferInstance
  intro i hi MY MZ energyY pushZ ρ K B S IZ ringsZ CZ tc e lc 𝔰 m₀ embY hb TZ divisorClass chow curveClass
  constructor
  · intro β
    exact finitePushforwardFibers (Z := Z) (Y := Y) (eZ.hom.left ≫ I.subschemeι)
      (by rw [Category.assoc]; exact Over.w eZ.hom) β
  · letI : IsClosedImmersion i := by dsimp only [i]; infer_instance
    letI : Field K := inferInstanceAs (Field (LaurentSeries ℂ))
    letI : Algebra ℂ K := inferInstanceAs (Algebra ℂ (LaurentSeries ℂ))
    letI : CharZero K :=
      charZero_of_injective_algebraMap (algebraMap ℂ (LaurentSeries ℂ)).injective
    letI : CommRing B := TauCeti.NovikovSeries.instCommRing
    letI : Algebra ℂ B := TauCeti.NovikovSeries.instAlgebra
    letI : CommRing S := MvPowerSeries.instCommRing
    letI := (blowupLaurent ℂ (r : ℤ)).2.1
    letI := (blowupLaurent ℂ (r : ℤ)).2.2.1
    have hfib : ∀ β : MY, {δ : MZ | pushZ δ = β}.Finite := fun β => finitePushforwardFibers i hi β
    have heven : ∀ H : σt, Even (db (hb H)) := fun H => by
      rw [show db (hb H) = eYt (eSYt H).1 from hdegreeYt (eSYt H).1]
      exact hodgeAdaptedBasis_even_degree Ỹ φYt eYt hφYt SYt hSYt (eSYt H)
    have hfinY : ∀ E : ℝ, {β : MY | energyY β ≤ E}.Finite := fun E =>
      (boundedDegreeFiniteness Y (smoothProjectiveComplexVariety_isGrothendieckProjective Y)
        n AY hAY E).1
    have hposY : ∀ β : MY, β ≠ 0 → 0 < energyY β :=
      positiveEnergyOnEffectiveNumericalClasses Y AY
        (smoothProjectiveComplexVariety_isGrothendieckProjective Y) hAY
    have hlc_zero : ∀ (w k : ℤ) (y : (blowupLaurent ℂ (r : ℤ)).1),
        y ∈ (blowupLaurent ℂ (r : ℤ)).grading w →
        w ≠ k * (if Even (r : ℤ) then (-2 : ℤ) else -1) → lc k y = 0 := by
      intro w k y hy hne
      exact blowupLaurent_coefficient_eq_zero ℂ (r : ℤ) hy hne
    obtain ⟨hlc, hdeg0Const⟩ := degreeZeroNovikovConstant
      (hdegA := by split_ifs <;> omega) lc hlc_zero tc.2.2.2
    have hembY : Function.Injective embY := fun a b h => Subtype.ext (congrArg Prod.fst h)
    have hcompat : ∀ E : ℝ, ∃ C : ℝ, ∀ (β : MY) (q : tc.1),
        (q : _) = embY β → energyY β < E → tc.2.2.1 q ≤ C := by
      intro E
      let Fset := (hfinY E).toFinset
      let f : MY → ℝ := fun β => if h : embY β ∈ tc.1 then tc.2.2.1 ⟨embY β, h⟩ else 0
      refine ⟨∑ β ∈ Fset, |f β|, fun β q hq hlt => ?_⟩
      have hβF : β ∈ Fset := (Set.Finite.mem_toFinset _).mpr hlt.le
      have hmem : embY β ∈ tc.1 := hq ▸ q.2
      have hqf : tc.2.2.1 q = f β := by
        have hqeq : q = ⟨embY β, hmem⟩ := Subtype.ext hq
        simp only [f, dif_pos hmem, hqeq]
      rw [hqf]
      exact (le_abs_self (f β)).trans
        (Finset.single_le_sum (fun b _ => abs_nonneg (f b)) hβF)
    have hcomp := fun (w : ℤ) (x : 𝔸) (hx : x ∈ ⨆ p : ZMod 2, grading (w, p)) =>
      component_eq_zero_of_mem_grading (R := ℂ) (A := 𝔸) (data := tc.2.2.2) (e := e)
        (grading := grading) (𝒜 := 𝒜) (F := F) hstruct (w := w) (x := x) hx
    have hς_ex : ∀ (j : Fin (r - 1)) (l : Fin (sZ + 1)),
        ∃ s : S, IsNovikovImage tc.2.2.2 lc m₀ embY energyY hb heven
          (e ((D.2.1 j).1.1 (eSZ l).1)) s :=
      fun j l => isNovikovImage_exists tc.2.2.2 lc m₀ hlc embY hembY energyY hcompat hb heven
        (e ((D.2.1 j).1.1 (eSZ l).1))
    let ς : Fin (r - 1) → Fin (sZ + 1) → S := fun j l => (hς_ex j l).choose
    have hς : ∀ j l, IsNovikovImage tc.2.2.2 lc m₀ embY energyY hb heven
        (e ((D.2.1 j).1.1 (eSZ l).1)) (ς j l) := fun j l => (hς_ex j l).choose_spec
    let c : Fin (r - 1) → Fin mZ → ℂ := fun j k =>
      ((MvPowerSeries.coeff (0 : σt →₀ ℕ) (ς j ⟨k.val + 1, by omega⟩)).coeff 0).coeff 0
    have h𝔰_pos : 0 < 𝔰 := by
      dsimp only [𝔰]
      split_ifs <;> omega
    have hm₀_pos : 0 < m₀ := Nat.div_pos (Nat.le_of_dvd hN hdiv) h𝔰_pos
    have hDeg_coord : ∀ (j : Fin (r - 1)) (l : Fin (LZ + 1)),
        (D.2.1 j).1.1 l ∈ (⨆ p : ZMod 2, grading (2 - (eC l : ℤ), p)) := by
      have hDeg' := hDeg
      rw [iritaniDegreeTwoClause_iff] at hDeg'
      exact fun j l => (hDeg'.2 j l).1
    have hc : ∀ j k, (MvPowerSeries.coeff (0 : σt →₀ ℕ)
        (ς j ⟨k.val + 1, by omega⟩)).coeff 0 = algebraMap ℂ K (c j k) := by
      intro j k
      have hdeg : (2 - (eC (eSZ ⟨k.val + 1, by omega⟩).1 : ℤ)) = 0 := by
        rw [show eC (eSZ ⟨k.val + 1, by omega⟩).1 = 2 from heSZdiv k]
        norm_num
      refine hdeg0Const embY energyY hb heven m₀ hm₀_pos _ _ (fun u hu => ?_)
        (hς j ⟨k.val + 1, by omega⟩)
      exact hcomp _ _ (hDeg_coord j (eSZ ⟨k.val + 1, by omega⟩).1) u (by rw [hdeg]; exact hu)
    letI : SmoothOfRelativeDimension (n - r) Z.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (n - r) (Z.scheme ↘ Base))
    obtain ⟨pZ, hpZ, _⟩ := (numericalPairing Z.over (n - r)).2
    let pairingZ : Fin mZ → MZ →+ ℂ := fun k =>
      (pZ (divisorClass k)).comp (effectiveNumericalCurveClasses Z.structureMap).subtype
    have hpair : ∀ k (δ : MZ) (u : oneCycleGroup Z.scheme),
        QuotientAddGroup.mk' (⨅ L, (oneCyclePairing Z.structureMap L).ker) u = δ.val →
          pairingZ k δ =
            mixedKroneckerPairing ℂ TZ 2 (divisorClass k) (curveClass u) := by
      intro k δ u hu
      change pZ (divisorClass k) δ.val = _
      rw [← hu]
      exact hpZ _ u
    have hsupp : ∀ j l (J : σt →₀ ℕ) (β : MY) (t : ℤ),
        ¬ ((N / (r - 1) : ℕ) : ℤ) ∣ t →
        ((MvPowerSeries.coeff J (ς j l)).coeff β).coeff t = 0 := by
      intro j l J β t ht
      have hw_even : Even (2 - (eC (eSZ l).1 : ℤ)) := by
        have h := hodgeAdaptedBasis_even_degree Z φZ eC hφZ SZ hSZ (eSZ l)
        have h2 : (2 : ℤ) ∣ (eC (eSZ l).1 : ℤ) := by exact_mod_cast even_iff_two_dvd.mp h
        exact even_iff_two_dvd.mpr (by simpa using dvd_sub (dvd_refl (2 : ℤ)) h2)
      have hmem_x : (D.2.1 j).1.1 (eSZ l).1 ∈
          ⨆ p : ZMod 2, grading (2 - (eC (eSZ l).1 : ℤ), p) := hDeg_coord j (eSZ l).1
      have hcase : m₀ = N / (r - 1) ∨
          (N / (r - 1) = 2 * m₀ ∧ (if Even (r : ℤ) then (-2 : ℤ) else -1) = -1) := by
        by_cases hr_even : Even r
        · left
          change N / (if Even r then r - 1 else 2 * (r - 1)) = _
          rw [if_pos hr_even]
        · right
          have hdiv' : 2 * (r - 1) ∣ N := by simpa [if_neg hr_even] using hdiv
          refine ⟨?_, if_neg fun hh => hr_even ((Int.even_natCast r).mp hh)⟩
          change N / (r - 1) = 2 * (N / (if Even r then r - 1 else 2 * (r - 1)))
          rw [if_neg hr_even]
          obtain ⟨q, rfl⟩ := hdiv'
          rw [Nat.mul_div_cancel_left q (by omega : 0 < 2 * (r - 1)),
            show 2 * (r - 1) * q = (r - 1) * (2 * q) by ring,
            Nat.mul_div_cancel_left _ (by omega : 0 < r - 1)]
      exact novikovImage_coeff_eq_zero_of_not_dvd lc hlc_zero tc.2.2.2 embY energyY hb heven
        m₀ hm₀_pos (N / (r - 1)) hcase (e ((D.2.1 j).1.1 (eSZ l).1)) _
        (hcomp _ _ hmem_x) hw_even
        (fun q => blowupTargetCompletion_degQ_even (R := ℂ) (X := Y.over) (I := I) (r := r)
          (hr := hr) (hcodim := hcodim) (model := standardProjectiveLineScalingAction Base)
          (g := g) (ω := ω) (d := db) q)
        (ς j l) (hς j l) J β t ht
    have hψ_ex := fun j : Fin (r - 1) => centerSubstitutionHom_character
      (energyOnEffectiveNumericalClasses (Z.scheme ↘ Base) AZ) energyY hposY hfinY
      pushZ hfib ρ ((N / (r - 1) : ℕ) : ℤ) ringsZ.polynomial
      (fun f hf => (ringsZ.polynomial_mem_iff f).mp hf)
      (Option.elim' (ς j 0) (fun idx : {i : Fin (sZ + 1) // mZ < i.val} => ς j idx.1)) mZ
      (fun k => ς j ⟨k.val + 1, by omega⟩) (c j) (fun k => hc j k) pairingZ
    exact ⟨heven, ς, c, pairingZ, fun j => (hψ_ex j).choose, hpair, hς, hsupp, hc,
      fun j => (hψ_ex j).choose_spec⟩

end

end HodgeAtoms
