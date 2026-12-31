module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image


public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map_public.IsTranslatedEulerCoefficientMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.degree_two_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_clause
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.base_change_charpoly
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.base_change_charpoly.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.euler_invariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.monic_lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant_coeff_mem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.charpoly_coeff_mem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.assembly_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.resultant_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.monic_pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.resultant_specialized_map_semiring

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry BigOperators
open scoped MvPowerSeries.WithPiTopology

open HodgeAtoms.TwistInvariance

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
local notation "Hℂ[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n

section

attribute [local irreducible] blowupLaurent coneBulkCoefficient
attribute [local irreducible] scalarFirstEulerOperator transportedHodgeSpaces baseChangeCharpoly
attribute [local irreducible] hodgeClassSpaces complexPointULiftToBetti
attribute [local irreducible] energyOnEffectiveNumericalClasses

attribute [local irreducible] blowupTargetCompletion
attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] admissibleParameterPullback smoothCenterBlowupVariety
attribute [local irreducible] equivariantCurveLattice laurentQuantumModules

variable (Y Z : SmoothProjectiveComplexVariety)
  (I : Y.scheme.IdealSheafData)
  [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ Y.over.hom)]
  (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ Y.over.hom))
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry Y.over I)
  (ω : AmpleRealDivisorClass DeformationCenter[Y.over,I].blowUp)
  (Nvec : FiniteLocallyFreeSheaf.FixedRank Z.scheme r)
  (hNvec : Nonempty (Nvec.1.obj ≅ SheafOfModules.dual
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
/-- The resultant of the Euler characteristic polynomials on the base block `V_Y` and
the center block `A_Z` is nonzero for every center summand. The coefficient maps use the
same Iritani datum and the joint constant term is taken in the common target.
The center shift is the image of the MR9 Fourier scalar in the Laurent
coordinate `𝔮^(-1/N)`. The characterization of the joint constant term is the
one in `constant_term_ring_hom`. For the center maps, coefficient-ring membership
gives polynomial representatives, and positive target energy and the divisor-origin
identity give summability of the divisor exponential. -/
@[blueprint "ROOT.nonempty.general_nonrational.initial_resultant"]
theorem initialResultant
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
      (standardProjectiveLineScalingAction Base) g ω Nvec hNvec AZ hAZ LZ φZ eC hφZ hunitZ
      db jZ hjZ hdZ ℓY hℓY ℓYt hℓYt τA z a Q b)
    (ops : @LaurentConeBulkOperators 𝔸 _ _ τA _ _ db z a Q b)
    (n : ℕ) (hn : SmoothOfRelativeDimension n Y.over.hom)
    (hnZ : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ Y.over.hom)) (hrn : r ≤ n)
    (hstruct : IsActualConeBulkStructure (blowupTargetCompletion (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db).2.2.2
      (((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B)) (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db))))
      grading 𝒜 F)
    (D : IritaniDecompositionData Y Z I eZ r hr hcodim g ω Nvec hNvec ℓY hℓY hiY ℓYt hℓYt hiYt db
      grading 𝒜 F gKir hKir AY hAY AYt hAYt LY φY eY hφY hunitY jY hjY hdegreeY
      LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ hg hstruct)
    (h5 : IritaniDegreeTwoClause Y Z I eZ r hr hcodim g ω Nvec hNvec ℓY hℓY hiY ℓYt hℓYt hiYt db
      grading 𝒜 F gKir hKir AY hAY AYt hAYt LY φY eY hφY hunitY jY hjY hdegreeY
      LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ hg hstruct D)
    (hInit : IritaniInitialClause Y Z I eZ r hr hcodim g ω Nvec hNvec ℓY hℓY hiY ℓYt hℓYt hiYt db
      grading 𝒜 F gKir hKir AY hAY AYt hAYt LY φY eY hφY hunitY jY hjY hdegreeY
      LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ hg hstruct D)
    (hH : IritaniHodgeEquivariance Y Z I eZ r hr hcodim g ω Nvec hNvec ℓY hℓY hiY ℓYt hℓYt hiYt db
      grading 𝒜 F gKir hKir AY hAY AYt hAYt LY φY eY hφY hunitY jY hjY hdegreeY
      LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ
      τA z a Q b ops n hn hnZ hrn hg hstruct D)
    (SYt : Finset (Fin (LYt + 1))) (SY : Finset (Fin (LY + 1))) (SZ : Finset (Fin (LZ + 1)))
    (hSYt : IsHodgeAdaptedBasis Ỹ φYt SYt) (hSY : IsHodgeAdaptedBasis Y φY SY)
    (hSZ : IsHodgeAdaptedBasis Z φZ SZ)
    (σ₀ : 𝔸 →ₐ[ℂ] 𝔸)
    (hσ₀ : @IsBulkFreeSubstitution 𝔸 _ _ τA _ _ db z a Q b ops σ₀
      (fun k => if ∃ α ∉ SYt, jYt α = k then 0 else b k))
    (m s : ℕ) (hms : m ≤ s)
    (k : {i : Fin (s + 1) // m < i.val} → ℕ) (hk : ∀ i, 2 ≤ k i)
    (idxY : Fin (s + 1) ≃ SY)
    (hidxY0 : (idxY 0).1 = 0)
    (hidxYdiv : ∀ j : Fin m, eY (idxY ⟨j.1 + 1, by omega⟩).1 = 2)
    (hidxYhigh : ∀ i : {i : Fin (s + 1) // m < i.val}, eY (idxY i.1).1 = 2 * k i)
    (V : Type) [instV : Fintype V] (idxYt : V ≃ SYt)
    (N : ℕ) (hN : 0 < N)
    (hdiv : ramificationIndex (r : ℤ) (by exact_mod_cast hr) ∣ N)
    (mZ sZ : ℕ) (hmZ : mZ ≤ sZ)
    (kZ : {i : Fin (sZ + 1) // mZ < i.val} → ℕ) (hkZ : ∀ i, 2 ≤ kZ i)
    (idxZ : Fin (sZ + 1) ≃ SZ)
    (hidxZ0 : (idxZ 0).1 = 0)
    (hidxZdiv : ∀ j : Fin mZ, eC (idxZ ⟨j.1 + 1, by omega⟩).1 = 2)
    (hidxZhigh : ∀ i : {i : Fin (sZ + 1) // mZ < i.val}, eC (idxZ i.1).1 = 2 * kZ i)
    (φHY : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y).1.1)
    (degHY : Fin (s + 1) → ℕ) (hφHY hunitHY hdeg2HY)
    (hdegHY : ∀ i, degHY i = eY (idxY i).1)
    (hbasisHY : ∀ i, complexPointULiftToBetti Y.over (φHY i).val =
      (quantumPoincareBasis Y φY).1 (idxY i).1)
    (φHZ : Module.Basis (Fin (sZ + 1)) ℂ (hodgeClassSpaces Z).1.1)
    (degHZ : Fin (sZ + 1) → ℕ) (hφHZ hunitHZ hdeg2HZ)
    (hdegHZ : ∀ i, degHZ i = eC (idxZ i).1)
    (hbasisHZ : ∀ i, complexPointULiftToBetti Z.over (φHZ i).val =
      (quantumPoincareBasis Z φZ).1 (idxZ i).1) :
    letI : Y.scheme.Over (Spec (.of ℂ)) := OverClass.ofHom Y.structureMap
    letI : LocallyOfFiniteType (Y.scheme ↘ Spec (.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType Y.structureMap)
    letI : LocallyOfFiniteType (Y.over.left ↘ Spec (.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType Y.structureMap)
    letI : IsLocallyNoetherian Y.over.left :=
      @LocallyOfFiniteType.isLocallyNoetherian _ _ Y.over.hom
        (inferInstanceAs (LocallyOfFiniteType Y.structureMap))
        (inferInstanceAs (IsLocallyNoetherian (Spec (.of ℂ))))
    letI : IsProper (Y.scheme ↘ Spec (.of ℂ)) := IsProjective.isProper (f := Y.structureMap)
    letI : SmoothOfRelativeDimension n (Y.scheme ↘ Spec (.of ℂ)) := hn
    letI := (blowupLaurent ℂ (r : ℤ)).2.1
    letI := (blowupLaurent ℂ (r : ℤ)).2.2.1
    let tc := blowupTargetCompletion (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db
    let e : 𝔸 ≃ₐ[ℂ] coneBulkCompletedAlgebra tc.2.2.2 := (fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B)) (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db))
    let lc : ℤ → (blowupLaurent ℂ (r : ℤ)).1 →ₗ[ℂ] ℂ :=
      fun q => (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 0 q
    let 𝔰 := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
    let MY := ↥(effectiveNumericalCurveClasses Y.structureMap)
    let energy := energyOnEffectiveNumericalClasses Y.structureMap AY
    let emb : MY →+ ((oneCycleGroup Y.over.left ⧸
      (⨅ L : InvertibleSheaf Y.over.left, (oneCyclePairing Y.over.hom L).ker)) ×
        (Fin 3 → ℤ)) :=
      (AddMonoidHom.inl _ (Fin 3 → ℤ)).comp (effectiveNumericalCurveClasses Y.structureMap).subtype
    let IY := Option {i : Fin (s + 1) // m < i.val}
    let rings := coefficientRings (F := ℂ) Y.scheme n AY hAY ℂ m s hms k hk
    let CY := ↥rings.polynomial
    let K := LaurentSeries ℂ
    let B := TauCeti.NovikovSeries K MY energy
    let S := MvPowerSeries V B
    let x_idx : IY → Fin (s + 1) := fun
      | none => 0
      | some i => i.1
    let d_idx : Fin m → Fin (s + 1) := fun j => ⟨j.1 + 1, by omega⟩
    let T := TopCat.of (ComplexPoint Y.over)
    let divisor (j : Fin m) := rationalToComplexCohomology T 2
      ((cochainModelComparison ℚ T 2).hom
        (DirectSum.component ℚ ℕ (fun k => ↥(Singular.Cohomology ℚ T k)) 2
          (φY (idxY (d_idx j)).1)))
    let chow := (TauCeti.AlgebraicGeometry.Chow.cycleClass (X := Y.scheme) (k := 1)).comp
      (AddSubgroup.inclusion (show oneCycleGroup Y.scheme ≤
        TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension Y.scheme 1 from fun _ hz =>
          TauCeti.AlgebraicGeometry.Chow.mem_cyclesOfDimension_iff.mpr fun x hx =>
            TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mpr
              ⟨1, hz x hx, rfl⟩))
    let cl : oneCycleGroup Y.scheme →+ Singular.Homology ℚ T 2 :=
      (projectiveCycleClass Y.over 1).toAddMonoidHom.comp
      ((TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom.comp chow)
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
    let MZ := ↥(effectiveNumericalCurveClasses Z.structureMap)
    let energyZ := energyOnEffectiveNumericalClasses Z.structureMap AZ
    let pushZ := numericalInclusionPushforward (Z := Z) (Y := Y) i hi
    let normalDegree : MZ →+ ℤ := (degreeOnNumericalQuotient Z.over.hom
      ((FiniteLocallyFreeSheaf.determinant Z.scheme r).obj Nvec)).comp
      (effectiveNumericalCurveClasses Z.over.hom).subtype
    let IZ := Option {i : Fin (sZ + 1) // mZ < i.val}
    let ringsZ := coefficientRings (F := ℂ) Z.scheme (n - r) AZ hAZ ℂ mZ sZ hmZ kZ hkZ
    let xIdxZ : IZ → Fin (sZ + 1) := Option.elim' 0 Subtype.val
    let dIdxZ (j : Fin mZ) : Fin (sZ + 1) := ⟨j.1 + 1, by omega⟩
    let TZ := TopCat.of (ComplexPoint Z.over)
    let divisorClass (k : Fin mZ) := rationalToComplexCohomology TZ 2
      ((cochainModelComparison ℚ TZ 2).hom ((φZ (idxZ (dIdxZ k)).1) 2))
    let chow := (TauCeti.AlgebraicGeometry.Chow.cycleClass (X := Z.scheme) (k := 1)).comp
      (AddSubgroup.inclusion (show oneCycleGroup Z.scheme ≤ TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension Z.scheme 1 from
        fun _ h => TauCeti.AlgebraicGeometry.Chow.mem_cyclesOfDimension_iff.mpr
          (fun x hx => TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mpr ⟨1, h x hx, rfl⟩)))
    let curveClass := (projectiveCycleClass Z.over 1).toAddMonoidHom.comp
      ((TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom.comp chow)
    let bY := (quantumPoincareBasis Y φY).1
    let bZ := (quantumPoincareBasis Z φZ).1
    letI : FiniteDimensional ℂ Hℂ[Y] := Module.Finite.of_basis bY
    letI : FiniteDimensional ℂ Hℂ[Z] := Module.Finite.of_basis bZ
    let highY : ∀ i : Fin (s + 1), m < i.val → ∃ k : ℕ, 2 ≤ k ∧ degHY i = 2 * k :=
      fun i hi => ⟨k ⟨i, hi⟩, hk ⟨i, hi⟩, (hdegHY i).trans (hidxYhigh ⟨i, hi⟩)⟩
    let highZ : ∀ i : Fin (sZ + 1), mZ < i.val → ∃ k : ℕ, 2 ≤ k ∧ degHZ i = 2 * k :=
      fun i hi => ⟨kZ ⟨i, hi⟩, hkZ ⟨i, hi⟩, (hdegHZ i).trans (hidxZhigh ⟨i, hi⟩)⟩
    let CbarY := TauCeti.NovikovSeries (MvPowerSeries IY ℂ) MY energy
    let CbarZ := TauCeti.NovikovSeries (MvPowerSeries IZ ℂ) MZ energyZ
    let eulerY := scalarFirstEulerOperator Y AY hAY s m hms
      φHY degHY hφHY hunitHY hdeg2HY highY LY bY
    let eulerZ := scalarFirstEulerOperator Z AZ hAZ sZ mZ hmZ
      φHZ degHZ hφHZ hunitHZ hdeg2HZ highZ LZ bZ
    let stableY := (scalarFirstEulerOperator_invariant Y AY hAY s m hms φHY degHY
      hφHY hunitHY hdeg2HY highY LY bY).2
    let stableZ := (scalarFirstEulerOperator_invariant Z AZ hAZ sZ mZ hmZ φHZ degHZ
      hφHZ hunitHZ hdeg2HZ highZ LZ bZ).1
    let intrinsicG := baseChangeCharpoly (K := ℂ) (R := CbarY) (V := Hℂ[Y])
      (transportedHodgeSpaces Y).2 eulerY stableY
    let intrinsicF := baseChangeCharpoly (K := ℂ) (R := CbarZ) (V := Hℂ[Z])
      (transportedHodgeSpaces Z).1 eulerZ stableZ
    let c (j : Fin (r - 1)) : K := -((r : K) - 1) *
      HahnSeries.single (-((N / (r - 1) : ℕ) : ℤ)) (lambdaPhase r j.val)
    let dimV := Module.finrank ℂ (transportedHodgeSpaces Y).2
    let dimA := Module.finrank ℂ (transportedHodgeSpaces Z).1
    ∃ (ev : S →+* K) (gY : Polynomial rings.finiteHomogeneous)
      (fZ : Polynomial ringsZ.finiteHomogeneous),
      (∀ t, ev t = (MvPowerSeries.coeff 0 t).coeff 0) ∧
      gY.map rings.finiteHomogeneous.subtype = intrinsicG ∧
      fZ.map ringsZ.finiteHomogeneous.subtype = intrinsicF ∧
      ∀ (heven : ∀ α : V, Even (db (jYt (idxYt α).1)))
        (τS : Fin (s + 1) → S) (ςS : Fin (r - 1) → Fin (sZ + 1) → S)
        (baseConstants : Fin m → ℂ) (centerConstants : Fin (r - 1) → Fin mZ → ℂ)
        (pairY : Fin m → MY →+ ℂ) (pairZ : Fin mZ → MZ →+ ℂ)
        (ψY : CY →+* S) (ψZ : Fin (r - 1) → (ringsZ.polynomial →+* S)),
        (∀ (j : Fin m) (β : MY) (u : oneCycleGroup Y.scheme),
          QuotientAddGroup.mk u = β.1 →
            pairY j β = mixedKroneckerPairing ℂ T 2 (divisor j) (cl u)) →
        (∀ j (δ : MZ) (u : oneCycleGroup Z.scheme),
          QuotientAddGroup.mk' (⨅ L, (oneCyclePairing Z.structureMap L).ker) u = δ.val →
            pairZ j δ = mixedKroneckerPairing ℂ TZ 2 (divisorClass j) (curveClass u)) →
        (∀ i, IsNovikovImage tc.2.2.2 lc (N / 𝔰) emb energy
          (fun α => jYt (idxYt α).1) heven (e (σ₀ (D.1.1.1 (idxY i).1))) (τS i)) →
        (∀ j i, IsNovikovImage tc.2.2.2 lc (N / 𝔰) emb energy
          (fun α => jYt (idxYt α).1) heven (e ((D.2.1 j).1.1 (idxZ i).1)) (ςS j i)) →
        IsTranslatedEulerCoefficientMap energy energy rings.polynomial
          (AddMonoidHom.id MY) (0 : MY →+ ℤ) pairY (τS ∘ x_idx) (τS ∘ d_idx) baseConstants ψY →
        (∀ j, IsTranslatedEulerCoefficientMap energyZ energy ringsZ.polynomial
          pushZ ((N / (r - 1)) • normalDegree) pairZ
          (ςS j ∘ xIdxZ) (ςS j ∘ dIdxZ) (centerConstants j) (ψZ j)) →
        ∀ j : Fin (r - 1),
          let G := gY.map (ψY.comp (Subring.inclusion rings.finiteHomogeneous_le_polynomial))
          let F := fZ.map ((ψZ j).comp (Subring.inclusion ringsZ.finiteHomogeneous_le_polynomial))
          let res : S := Polynomial.resultant G F
          G.map ev = Polynomial.X ^ dimV ∧
          F.map ev = (Polynomial.X - Polynomial.C (c j)) ^ dimA ∧
          c j ≠ 0 ∧
          ev res = (-c j) ^ (dimV * dimA) ∧
          res ≠ 0 := by
  classical
  intro tc e lc 𝔰 MY energy emb IY rings CY K B S x_idx d_idx T divisor chow cl
    i hi MZ energyZ pushZ normalDegree IZ ringsZ xIdxZ dIdxZ TZ divisorClass chowZ curveClass
    bY bZ highY highZ CbarY CbarZ eulerY eulerZ stableY stableZ
    intrinsicG intrinsicF c dimV dimA
  letI : FiniteDimensional ℂ Hℂ[Y] := Module.Finite.of_basis bY
  letI : FiniteDimensional ℂ Hℂ[Z] := Module.Finite.of_basis bZ
  letI : SmoothOfRelativeDimension (n - r) Z.structureMap := by
    change SmoothOfRelativeDimension (n - r) Z.over.hom
    have his : eZ.hom.left ≫ (I.subschemeι ≫ Y.over.hom) = Z.over.hom := Over.w eZ.hom
    rw [← his]
    simpa only [Nat.zero_add] using
      (smoothOfRelativeDimension_comp (n := 0) (m := n - r) (f := eZ.hom.left)
        (g := I.subschemeι ≫ Y.over.hom) (hg := hnZ))
  letI : Y.scheme.Over (Spec (.of ℂ)) := OverClass.ofHom Y.structureMap
  letI : Z.scheme.Over (Spec (.of ℂ)) := OverClass.ofHom Z.structureMap
  letI : IsProper (Y.scheme ↘ Spec ↧ℂ) := IsProjective.isProper (f := Y.structureMap)
  letI : IsProper (Z.scheme ↘ Spec ↧ℂ) := show IsProper Z.structureMap from inferInstance
  letI : SmoothOfRelativeDimension n (Y.scheme ↘ Spec ↧ℂ) := hn
  letI : SmoothOfRelativeDimension (n - r) (Z.scheme ↘ Spec ↧ℂ) :=
    inferInstanceAs (SmoothOfRelativeDimension (n - r) Z.structureMap)
  letI : Y.over.left.Over (Spec (.of ℂ)) := inferInstanceAs (Y.scheme.Over (Spec (.of ℂ)))
  letI : Z.over.left.Over (Spec (.of ℂ)) := inferInstanceAs (Z.scheme.Over (Spec (.of ℂ)))
  letI : IsProper (Y.over.left ↘ Spec ↧ℂ) := IsProjective.isProper (f := Y.structureMap)
  letI : IsProper (Z.over.left ↘ Spec ↧ℂ) := show IsProper Z.structureMap from inferInstance
  letI : SmoothOfRelativeDimension n Y.structureMap := hn
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim Y.scheme)
      (Y.over.left ↘ Spec ↧ℂ) :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.scheme) Y.structureMap)
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim Z.scheme)
      (Z.over.left ↘ Spec ↧ℂ) :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Z.scheme) Z.structureMap)
  letI : SmoothOfRelativeDimension n (Y.over.left ↘ Spec ↧ℂ) :=
    inferInstanceAs (SmoothOfRelativeDimension n Y.structureMap)
  letI : SmoothOfRelativeDimension (n - r) (Z.over.left ↘ Spec ↧ℂ) :=
    inferInstanceAs (SmoothOfRelativeDimension (n - r) Z.structureMap)
  refine Exists.elim (initialResultantSpecializationImages Y Z I eZ r hr hcodim g ω Nvec hNvec
      ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F
      gKir hKir hg AY hAY AYt hAYt LY φY eY hφY hunitY jY hjY hdegreeY
      LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt
      AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ
      τA z a Q b hpres ops n hn hnZ hrn hstruct D h5 hInit hH
      SYt SY SZ hSYt hSY hSZ σ₀ hσ₀ m s hms k hk
      idxY hidxY0 hidxYdiv hidxYhigh
      V idxYt N hN hdiv mZ sZ hmZ kZ hkZ
      idxZ hidxZ0 hidxZdiv hidxZhigh
      φHY degHY hφHY hunitHY hdeg2HY hdegHY hbasisHY
      φHZ degHZ hφHZ hunitHZ hdeg2HZ hdegHZ hbasisHZ) ?_
  intro ev hspec
  have hev := hspec.1
  have himg := hspec.2
  have hmemPair := initialResultant_coeff_mem Y Z I eZ r hr hcodim g ω Nvec hNvec
    ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F
    gKir hKir hg AY hAY AYt hAYt LY φY eY hφY hunitY jY hjY hdegreeY
    LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt
    AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ
    τA z a Q b hpres ops n hn hnZ hrn hstruct D h5 hInit hH
    SYt SY SZ hSYt hSY hSZ σ₀ hσ₀ m s hms k hk
    idxY hidxY0 hidxYdiv hidxYhigh
    V idxYt N hN hdiv mZ sZ hmZ kZ hkZ
    idxZ hidxZ0 hidxZdiv hidxZhigh
    φHY degHY hφHY hunitHY hdeg2HY hdegHY hbasisHY
    φHZ degHZ hφHZ hunitHZ hdeg2HZ hdegHZ hbasisHZ
  refine Exists.elim
    (exists_polynomial_lift_of_coeff_mem rings.finiteHomogeneous intrinsicG hmemPair.1) ?_
  intro gY hgY
  refine Exists.elim
    (exists_polynomial_lift_of_coeff_mem ringsZ.finiteHomogeneous intrinsicF hmemPair.2) ?_
  intro fZ hfZ
  refine ⟨ev, gY, fZ, hev, hgY, hfZ, ?_⟩
  intro heven τS ςS baseConstants centerConstants pairY pairZ ψY ψZ hpairY hpairZ
    hNovY hNovZ hIsY hIsZ
  have hmonic := initialResultant_monic_pair Y Z I eZ r hr hcodim g ω Nvec hNvec
    ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F
    gKir hKir hg AY hAY AYt hAYt LY φY eY hφY hunitY jY hjY hdegreeY
    LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt
    AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ
    τA z a Q b hpres ops n hn hnZ hrn hstruct D h5 hInit hH
    SYt SY SZ hSYt hSY hSZ σ₀ hσ₀ m s hms k hk
    idxY hidxY0 hidxYdiv hidxYhigh
    V idxYt N hN hdiv mZ sZ hmZ kZ hkZ
    idxZ hidxZ0 hidxZdiv hidxZhigh
    φHY degHY hφHY hunitHY hdeg2HY hdegHY hbasisHY
    φHZ degHZ hφHZ hunitHZ hdeg2HZ hdegHZ hbasisHZ
    gY fZ hgY hfZ
  have hgYmonic := hmonic.1
  have hfZmonic := hmonic.2
  have himg' := himg heven τS ςS baseConstants centerConstants pairY pairZ ψY ψZ hpairY hpairZ
    hNovY hNovZ hIsY hIsZ gY fZ hgY hfZ
  intro j
  intro G F res
  have hFmap' : (fZ.map ((ψZ j).comp
      (Subring.inclusion ringsZ.finiteHomogeneous_le_polynomial))).map ev =
      (Polynomial.X - Polynomial.C (c j)) ^ dimA := (himg'.2 j).2
  have hGmap' : (gY.map (ψY.comp
      (Subring.inclusion rings.finiteHomogeneous_le_polynomial))).map ev =
      Polynomial.X ^ dimV := himg'.1
  exact @resultant_specialized_map_semiring
    ↥rings.finiteHomogeneous ↥ringsZ.finiteHomogeneous S K
    (inferInstance : Semiring ↥rings.finiteHomogeneous)
    (inferInstance : Semiring ↥ringsZ.finiteHomogeneous)
    (inferInstance : CommRing S)
    (inferInstance : Field K)
    (ψY.comp (Subring.inclusion rings.finiteHomogeneous_le_polynomial))
    ((ψZ j).comp (Subring.inclusion ringsZ.finiteHomogeneous_le_polynomial))
    ev gY fZ hgYmonic hfZmonic dimV dimA (c j) (himg'.2 j).1 hGmap' hFmap'


end

end HodgeAtoms

