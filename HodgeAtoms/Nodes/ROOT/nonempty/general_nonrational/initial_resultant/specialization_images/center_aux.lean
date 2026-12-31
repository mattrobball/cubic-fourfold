module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image
public import Mathlib.Algebra.Polynomial.Eval.Defs
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map_public.IsTranslatedEulerCoefficientMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.connection_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.degree_two_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.homogeneity_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_clause
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.parameter_laurent_support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.xy_free_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.base_change_charpoly
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.euler_invariance
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.constant_term_ring_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.base_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.filtered_values.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.cone_bulk_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.target_completion_degree_even
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.support_divisibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.laurent_coefficient_zero
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.coordinates_mem_grading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.support_of_ramification
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.translated_coefficient_formula
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.transported_hodge_spaces.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.parity_helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_coefficient_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.support_of_ramification_graded
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.transported_fst_finrank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.divT_aux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.coeffs_aux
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
/-- The intrinsic base and center Euler polynomials of one Iritani decomposition
specialize under its coefficient maps at a common bulk and Novikov origin. -/
theorem specializationImagesCenterAux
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
    let e := (fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B)) (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ Y.over I r hr hcodim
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
    let incY := Subring.inclusion rings.finiteHomogeneous_le_polynomial
    let incZ := Subring.inclusion ringsZ.finiteHomogeneous_le_polynomial
    ∀ (ev : S →+* K), (∀ t, ev t = (MvPowerSeries.coeff 0 t).coeff 0) →
      ∀ (heven : ∀ α : V, Even (db (jYt (idxYt α).1)))
        (ςS : Fin (r - 1) → Fin (sZ + 1) → S)
        (centerConstants : Fin (r - 1) → Fin mZ → ℂ)
        (pairZ : Fin mZ → MZ →+ ℂ)
        (ψZ : Fin (r - 1) → (ringsZ.polynomial →+* S)),
        (∀ j (δ : MZ) (u : oneCycleGroup Z.scheme),
          QuotientAddGroup.mk' (⨅ L, (oneCyclePairing Z.structureMap L).ker) u = δ.val →
            pairZ j δ = mixedKroneckerPairing ℂ TZ 2 (divisorClass j) (curveClass u)) →
        (∀ j i, IsNovikovImage tc.2.2.2 lc (N / 𝔰) emb energy
          (fun α => jYt (idxYt α).1) heven (e ((D.2.1 j).1.1 (idxZ i).1)) (ςS j i)) →
        (∀ j, IsTranslatedEulerCoefficientMap energyZ energy ringsZ.polynomial
          pushZ ((N / (r - 1)) • normalDegree) pairZ
          (ςS j ∘ xIdxZ) (ςS j ∘ dIdxZ) (centerConstants j) (ψZ j)) →
        ∀ (fZ : Polynomial ringsZ.finiteHomogeneous),
          fZ.map ringsZ.finiteHomogeneous.subtype = intrinsicF →
          ∀ j : Fin (r - 1),
            c j ≠ 0 ∧
            (fZ.map ((ψZ j).comp incZ)).map ev =
              (Polynomial.X - Polynomial.C (c j)) ^ dimA := by
  intro tc e lc 𝔰 MY energy emb IY rings CY K B S x_idx d_idx T divisor _ cl i hi MZ energyZ
    pushZ normalDegree IZ ringsZ xIdxZ dIdxZ TZ divisorClass chow curveClass bY bZ highY highZ
    CbarY CbarZ eulerY eulerZ stableY stableZ intrinsicG intrinsicF c dimV dimA incY incZ
  letI := (blowupLaurent ℂ (r : ℤ)).2.1
  letI := (blowupLaurent ℂ (r : ℤ)).2.2.1
  letI : Field K := inferInstanceAs (Field (LaurentSeries ℂ))
  letI : Algebra ℂ K := inferInstanceAs (Algebra ℂ (LaurentSeries ℂ))
  letI : CharZero K :=
    charZero_of_injective_algebraMap (algebraMap ℂ (LaurentSeries ℂ)).injective
  letI : CommRing B := TauCeti.NovikovSeries.instCommRing
  letI : Algebra ℂ B := TauCeti.NovikovSeries.instAlgebra
  letI : CommRing S := MvPowerSeries.instCommRing
  intro ev hev heven ςS centerConstants pairZ ψZ hpairZ hς hmapZ fZ hfZ
  have h𝔰 : (if Even r then r - 1 else 2 * (r - 1) : ℕ)
      = ramificationIndex (r : ℤ) (by exact_mod_cast hr) :=
    ramificationIndex_eq_ite r hr
  have hdivT : ∀ j l (J : V →₀ ℕ) (β : MY) (t : ℤ),
      ¬ ((N / (r - 1) : ℕ) : ℤ) ∣ t →
        ((MvPowerSeries.coeff J (ςS j l)).coeff β).coeff t = 0 :=
    specializationImagesDivTAux (Y := Y) (Z := Z) (I := I) (eZ := eZ) (r := r) (hr := hr) (hcodim := hcodim) (g := g) (ω := ω) (Nvec := Nvec) (hNvec := hNvec) (ℓY := ℓY) (hℓY := hℓY) (hiY := hiY) (ℓYt := ℓYt) (hℓYt := hℓYt) (hiYt := hiYt) (db := db) (grading := grading) (𝒜 := 𝒜) (F := F) (gKir := gKir) (hKir := hKir) (hg := hg) (AY := AY) (hAY := hAY) (AYt := AYt) (hAYt := hAYt) (LY := LY) (φY := φY) (eY := eY) (hφY := hφY) (hunitY := hunitY) (jY := jY) (hjY := hjY) (hdegreeY := hdegreeY) (LYt := LYt) (φYt := φYt) (eYt := eYt) (hφYt := hφYt) (hunitYt := hunitYt) (jYt := jYt) (hjYt := hjYt) (hdegreeYt := hdegreeYt) (AZ := AZ) (hAZ := hAZ) (LZ := LZ) (φZ := φZ) (eC := eC) (hφZ := hφZ) (hunitZ := hunitZ) (jZ := jZ) (hjZ := hjZ) (hdZ := hdZ) (τA := τA) (z := z) (a := a) (Q := Q) (b := b) (hpres := hpres) (ops := ops) (n := n) (hn := hn) (hnZ := hnZ) (hrn := hrn) (hstruct := hstruct) (D := D) (h5 := h5) (hInit := hInit) (hH := hH) (SYt := SYt) (SY := SY) (SZ := SZ) (hSYt := hSYt) (hSY := hSY) (hSZ := hSZ) (σ₀ := σ₀) (hσ₀ := hσ₀) (m := m) (s := s) (hms := hms) (k := k) (hk := hk) (idxY := idxY) (hidxY0 := hidxY0) (hidxYdiv := hidxYdiv) (hidxYhigh := hidxYhigh) (V := V) (idxYt := idxYt) (N := N) (hN := hN) (hdiv := hdiv) (mZ := mZ) (sZ := sZ) (hmZ := hmZ) (kZ := kZ) (hkZ := hkZ) (idxZ := idxZ) (hidxZ0 := hidxZ0) (hidxZdiv := hidxZdiv) (hidxZhigh := hidxZhigh) (φHY := φHY) (degHY := degHY) (hφHY := hφHY) (hunitHY := hunitHY) (hdeg2HY := hdeg2HY) (hdegHY := hdegHY) (hbasisHY := hbasisHY) (φHZ := φHZ) (degHZ := degHZ) (hφHZ := hφHZ) (hunitHZ := hunitHZ) (hdeg2HZ := hdeg2HZ) (hdegHZ := hdegHZ) (hbasisHZ := hbasisHZ) heven ςS hς
  have hczero := specializationImagesCenterZero
    (Y := Y) (Z := Z) (I := I) (eZ := eZ) (r := r) (hr := hr) (hcodim := hcodim)
    (g := g) (ω := ω) (Nvec := Nvec) (hNvec := hNvec)
    (ℓY := ℓY) (hℓY := hℓY) (hiY := hiY)
    (ℓYt := ℓYt) (hℓYt := hℓYt) (hiYt := hiYt) (db := db)
    (grading := grading) (𝒜 := 𝒜) (F := F)
    (gKir := gKir) (hKir := hKir) (hg := hg)
    (AY := AY) (hAY := hAY) (AYt := AYt) (hAYt := hAYt)
    (LY := LY) (φY := φY) (eY := eY) (hφY := hφY) (hunitY := hunitY)
    (jY := jY) (hjY := hjY) (hdegreeY := hdegreeY)
    (LYt := LYt) (φYt := φYt) (eYt := eYt) (hφYt := hφYt) (hunitYt := hunitYt)
    (jYt := jYt) (hjYt := hjYt) (hdegreeYt := hdegreeYt)
    (AZ := AZ) (hAZ := hAZ) (LZ := LZ) (φZ := φZ) (eC := eC)
    (hφZ := hφZ) (hunitZ := hunitZ) (jZ := jZ) (hjZ := hjZ) (hdZ := hdZ)
    (τA := τA) (z := z) (a := a) (Q := Q) (b := b)
    (hpres := hpres) (ops := ops) (n := n) (hn := hn) (hnZ := hnZ) (hrn := hrn)
    (hstruct := hstruct) (D := D) (h5 := h5) (hInit := hInit) (hH := hH)
    (SYt := SYt) (SY := SY) (SZ := SZ) (hSYt := hSYt) (hSY := hSY) (hSZ := hSZ)
    (σ₀ := σ₀) (hσ₀ := hσ₀)
    (m := m) (s := s) (hms := hms) (k := k) (hk := hk)
    (idxY := idxY) (hidxY0 := hidxY0) (hidxYdiv := hidxYdiv) (hidxYhigh := hidxYhigh)
    (V := V) (idxYt := idxYt) (N := N) (hN := hN) (hdiv := hdiv)
    (mZ := mZ) (sZ := sZ) (hmZ := hmZ) (kZ := kZ) (hkZ := hkZ)
    (idxZ := idxZ) (hidxZ0 := hidxZ0) (hidxZdiv := hidxZdiv) (hidxZhigh := hidxZhigh)
    (φHY := φHY) (degHY := degHY) (hφHY := hφHY) (hunitHY := hunitHY)
    (hdeg2HY := hdeg2HY) (hdegHY := hdegHY) (hbasisHY := hbasisHY)
    (φHZ := φHZ) (degHZ := degHZ) (hφHZ := hφHZ) (hunitHZ := hunitHZ)
    (hdeg2HZ := hdeg2HZ) (hdegHZ := hdegHZ) (hbasisHZ := hbasisHZ)
    ςS centerConstants pairZ ψZ hmapZ
  have hcoeffs :=
    specializationImagesCoeffsAux (Y := Y) (Z := Z) (I := I) (eZ := eZ) (r := r) (hr := hr) (hcodim := hcodim) (g := g) (ω := ω) (Nvec := Nvec) (hNvec := hNvec) (ℓY := ℓY) (hℓY := hℓY) (hiY := hiY) (ℓYt := ℓYt) (hℓYt := hℓYt) (hiYt := hiYt) (db := db) (grading := grading) (𝒜 := 𝒜) (F := F) (gKir := gKir) (hKir := hKir) (hg := hg) (AY := AY) (hAY := hAY) (AYt := AYt) (hAYt := hAYt) (LY := LY) (φY := φY) (eY := eY) (hφY := hφY) (hunitY := hunitY) (jY := jY) (hjY := hjY) (hdegreeY := hdegreeY) (LYt := LYt) (φYt := φYt) (eYt := eYt) (hφYt := hφYt) (hunitYt := hunitYt) (jYt := jYt) (hjYt := hjYt) (hdegreeYt := hdegreeYt) (AZ := AZ) (hAZ := hAZ) (LZ := LZ) (φZ := φZ) (eC := eC) (hφZ := hφZ) (hunitZ := hunitZ) (jZ := jZ) (hjZ := hjZ) (hdZ := hdZ) (τA := τA) (z := z) (a := a) (Q := Q) (b := b) (hpres := hpres) (ops := ops) (n := n) (hn := hn) (hnZ := hnZ) (hrn := hrn) (hstruct := hstruct) (D := D) (h5 := h5) (hInit := hInit) (hH := hH) (SYt := SYt) (SY := SY) (SZ := SZ) (hSYt := hSYt) (hSY := hSY) (hSZ := hSZ) (σ₀ := σ₀) (hσ₀ := hσ₀) (m := m) (s := s) (hms := hms) (k := k) (hk := hk) (idxY := idxY) (hidxY0 := hidxY0) (hidxYdiv := hidxYdiv) (hidxYhigh := hidxYhigh) (V := V) (idxYt := idxYt) (N := N) (hN := hN) (hdiv := hdiv) (mZ := mZ) (sZ := sZ) (hmZ := hmZ) (kZ := kZ) (hkZ := hkZ) (idxZ := idxZ) (hidxZ0 := hidxZ0) (hidxZdiv := hidxZdiv) (hidxZhigh := hidxZhigh) (φHY := φHY) (degHY := degHY) (hφHY := hφHY) (hunitHY := hunitHY) (hdeg2HY := hdeg2HY) (hdegHY := hdegHY) (hbasisHY := hbasisHY) (φHZ := φHZ) (degHZ := degHZ) (hφHZ := hφHZ) (hunitHZ := hunitHZ) (hdeg2HZ := hdeg2HZ) (hdegHZ := hdegHZ) (hbasisHZ := hbasisHZ) ςS centerConstants pairZ ψZ hmapZ
  have hcenter := centerImages
    (Y := Y) (Z := Z) (I := I) (eZ := eZ) (r := r) (hr := hr) (hcodim := hcodim)
    (g := g) (ω := ω) (NZ := Nvec) (hNZ := hNvec)
    (ℓY := ℓY) (hℓY := hℓY) (hiY := hiY)
    (ℓYt := ℓYt) (hℓYt := hℓYt) (hiYt := hiYt) (db := db)
    (grading := grading) (𝒜 := 𝒜) (F := F)
    (gKir := gKir) (hKir := hKir) (hg := hg)
    (AY := AY) (hAY := hAY) (AYt := AYt) (hAYt := hAYt)
    (LY := LY) (φY := φY) (eY := eY) (hφY := hφY) (hunitY := hunitY)
    (jY := jY) (hjY := hjY) (hdegreeY := hdegreeY)
    (LYt := LYt) (φYt := φYt) (eYt := eYt) (hφYt := hφYt) (hunitYt := hunitYt)
    (jYt := jYt) (hjYt := hjYt) (hdegreeYt := hdegreeYt)
    (AZ := AZ) (hAZ := hAZ) (LZ := LZ) (φZ := φZ) (eC := eC)
    (hφZ := hφZ) (hunitZ := hunitZ)
    (jZ := jZ) (hjZ := hjZ) (hdZ := hdZ)
    (τA := τA) (z := z) (a := a) (Q := Q) (b := b)
    (ops := ops) (n := n) (hn := hn) (hnZ := hnZ) (hrn := hrn)
    (hstruct := hstruct) (D := D) (hDeg := h5) (hinit := hInit)
    (SYt := SYt) (SZ := SZ) (hSYt := hSYt) (hSZ := hSZ)
    (mZ := mZ) (sZ := sZ) (hmZ := hmZ) (kZ := kZ) (hkZ := hkZ)
    (eSZ := idxZ) (heSZ0 := hidxZ0) (heSZdiv := hidxZdiv) (heSZhigh := hidxZhigh)
    (σt := V) (eSYt := idxYt)
    (N := N) (hN := hN) (hdiv := by rw [h𝔰]; exact hdiv)
    (φH := φHZ) (degH := degHZ)
    (hφH := by
      intro j
      obtain ⟨p, a, hdeg, ha⟩ := hφHZ j
      exact ⟨p, a.1, hdeg, ha⟩)
    (hunitH := hunitHZ) (hdegH := hdegHZ) (hdegH2 := hdeg2HZ)
    (hdegHhigh := fun i => (hdegHZ i.1).trans (hidxZhigh i))
    (hbasisH := hbasisHZ)
    (heven := heven) (ς := ςS) (c := centerConstants)
    (pairingZ := pairZ) (ψ := ψZ)
    hpairZ
    (fun j l => by rw [h𝔰]; exact hς j l)
    hdivT
    hczero
    hcoeffs
    ev hev fZ hfZ
  have hdimA : dimA = sZ + 1 := by
    dsimp only [dimA]
    rw [transportedHodgeSpaces_fst_finrank Z φHZ, Fintype.card_fin]
  intro j
  obtain ⟨hcjne, hcjeq⟩ := hcenter j
  refine ⟨hcjne, ?_⟩
  rw [hdimA]
  have hincZ : incZ =
      Subring.inclusion ringsZ.finiteHomogeneous_le_polynomial := rfl
  have hc : c j = -((r : K) - 1) *
      HahnSeries.single (-((N / (r - 1) : ℕ) : ℤ)) (lambdaPhase r j.val) := rfl
  rw [← Polynomial.map_map, hincZ, hc]
  exact hcjeq

end

end HodgeAtoms

