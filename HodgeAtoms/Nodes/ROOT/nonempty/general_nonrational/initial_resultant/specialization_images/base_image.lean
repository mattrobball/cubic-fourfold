module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image

public import Mathlib.Algebra.Polynomial.Eval.Defs
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map_public.IsTranslatedEulerCoefficientMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.degree_two_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_clause
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.base_change_charpoly
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.euler_invariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.base_image.unit_origin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.base_image.hodge_charpoly_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.base_image.novikov_origin_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.base_image.positive_weight_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.base_image.ev_base_map_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility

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
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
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
/-- The intrinsic Euler characteristic polynomial on the base weight-two Hodge
space specializes to a power of the polynomial variable at the joint origin. -/
@[blueprint "ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.base_image"]
theorem initialResultantBaseImage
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
    (SYt : Finset (Fin (LYt + 1))) (SY : Finset (Fin (LY + 1)))
    (hSYt : IsHodgeAdaptedBasis Ỹ φYt SYt) (hSY : IsHodgeAdaptedBasis Y φY SY)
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
    (φHY : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y).1.1)
    (degHY : Fin (s + 1) → ℕ) (hφHY hunitHY hdeg2HY)
    (hdegHY : ∀ i, degHY i = eY (idxY i).1)
    (hbasisHY : ∀ i, complexPointULiftToBetti Y.over (φHY i).val =
      (quantumPoincareBasis Y φY).1 (idxY i).1) :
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
    let bY := (quantumPoincareBasis Y φY).1
    letI : FiniteDimensional ℂ Hℂ[Y] := Module.Finite.of_basis bY
    let highY : ∀ i : Fin (s + 1), m < i.val → ∃ k : ℕ, 2 ≤ k ∧ degHY i = 2 * k :=
      fun i hi => ⟨k ⟨i, hi⟩, hk ⟨i, hi⟩, (hdegHY i).trans (hidxYhigh ⟨i, hi⟩)⟩
    let CbarY := TauCeti.NovikovSeries (MvPowerSeries IY ℂ) MY energy
    let eulerY := scalarFirstEulerOperator Y AY hAY s m hms
      φHY degHY hφHY hunitHY hdeg2HY highY LY bY
    let stableY := (scalarFirstEulerOperator_invariant Y AY hAY s m hms φHY degHY
      hφHY hunitHY hdeg2HY highY LY bY).2
    let intrinsicG := baseChangeCharpoly (K := ℂ) (R := CbarY) (V := Hℂ[Y])
      (transportedHodgeSpaces Y).2 eulerY stableY
    let dimV := Module.finrank ℂ (transportedHodgeSpaces Y).2
    ∀ (heven : ∀ α : V, Even (db (jYt (idxYt α).1)))
      (τS : Fin (s + 1) → S) (baseConstants : Fin m → ℂ)
      (pairY : Fin m → MY →+ ℂ) (ψY : CY →+* S),
      (∀ (j : Fin m) (β : MY) (u : oneCycleGroup Y.scheme),
        QuotientAddGroup.mk u = β.1 →
          pairY j β = mixedKroneckerPairing ℂ T 2 (divisor j) (cl u)) →
      (∀ i, IsNovikovImage tc.2.2.2 lc (N / 𝔰) emb energy
        (fun α => jYt (idxYt α).1) heven (e (σ₀ (D.1.1.1 (idxY i).1))) (τS i)) →
      IsTranslatedEulerCoefficientMap energy energy rings.polynomial
        (AddMonoidHom.id MY) (0 : MY →+ ℤ) pairY (τS ∘ x_idx) (τS ∘ d_idx) baseConstants ψY →
      ∀ (ev : S →+* K), (∀ t, ev t = (MvPowerSeries.coeff 0 t).coeff 0) →
      ∀ (gY : Polynomial rings.finiteHomogeneous),
        gY.map rings.finiteHomogeneous.subtype = intrinsicG →
        (gY.map (ψY.comp (Subring.inclusion rings.finiteHomogeneous_le_polynomial))).map ev =
          Polynomial.X ^ dimV := by
  classical
  intro tc e lc 𝔰 MY energy emb IY rings CY K B S x_idx d_idx T divisor chow cl bY highY
    CbarY eulerY stableY intrinsicG dimV heven τS baseConstants pairY ψY hpair hτ hmap ev hev gY hgY
  let : Y.scheme.Over (Spec (.of ℂ)) := OverClass.ofHom Y.structureMap
  have : LocallyOfFiniteType (Y.scheme ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType Y.structureMap)
  have : IsProper (Y.scheme ↘ Spec (.of ℂ)) := IsProjective.isProper (f := Y.structureMap)
  have : SmoothOfRelativeDimension n (Y.scheme ↘ Spec (.of ℂ)) := hn
  let : CommRing (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.1
  let : Algebra ℂ (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.2.1
  have : FiniteDimensional ℂ Hℂ[Y] := Module.Finite.of_basis bY
  have hdegreeZero : eY 0 = 0 := by
    obtain ⟨a, ha⟩ := hφY 0
    by_contra hne
    have h := congrArg (fun x : ⨁ n : ℕ, Singular.Cohomology ℚ T n => x (eY 0))
      (ha.symm.trans hunitY)
    rw [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ hne] at h
    exact φY.ne_zero 0 (by simp [ha, h])
  have hunit : ev (τS 0) = 0 := by
    have horigin : coneBulkCoefficient tc.2.2.2 0 (0, ∅)
        (e (σ₀ (D.1.1.1 (idxY 0).1))) = 0 :=
      baseUnitOriginCoefficient Y Z I eZ r hr hcodim g ω Nvec hNvec
        ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F gKir hKir hg AY hAY AYt hAYt
        LY φY eY hφY hunitY jY hjY hdegreeY LYt φYt eYt hφYt hunitYt jYt hjYt hdegreeYt
        AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ τA z a Q b hpres ops n hn hstruct D h5 hInit
        SYt σ₀ hσ₀ (idxY 0).1 (by rw [hidxY0]; exact hdegreeZero)
    rw [hev]
    exact novikovOriginCoeff_eq_zero tc.2.2.2 lc (N / 𝔰) emb energy
      (fun α => jYt (idxYt α).1) heven
      (x := e (σ₀ (D.1.1.1 (idxY 0).1))) (s := τS 0) (hτ 0) horigin
  have hkDeg (i : {i : Fin (s + 1) // m < i.val}) : degHY i.1 = 2 * k i :=
    (hdegHY i.1).trans (hidxYhigh i)
  obtain ⟨hmonic, hdegree, hweight⟩ := baseHodgeCharpolyZeroCurveWeight Y AY hAY s m hms φHY
    degHY hφHY hunitHY hdeg2HY highY LY bY k hkDeg
  have hgMonic : gY.Monic :=
    Polynomial.monic_of_injective (f := rings.finiteHomogeneous.subtype)
      Subtype.val_injective (hgY.symm ▸ hmonic)
  have hgDegree : gY.natDegree = dimV := by
    rw [← hgMonic.natDegree_map rings.finiteHomogeneous.subtype, hgY]
    exact hdegree
  have hpositive (β : MY) (hβ : β ≠ 0) : 0 < energy β :=
    positiveEnergyOnEffectiveNumericalClasses Y AY
      (smoothProjectiveComplexVariety_isGrothendieckProjective Y) hAY β hβ
  obtain ⟨coeff₀, hcoeff₀, hEvaluation⟩ := (evBaseMapFormula rings hpositive hmap ev hev).2
  let inc := Subring.inclusion rings.finiteHomogeneous_le_polynomial
  let bulk : IY → K := ev ∘ (τS ∘ x_idx)
  let weight (i : {i : Fin (s + 1) // m < i.val}) : ℤ := 2 - 2 * (k i : ℤ)
  let specialized := ev.comp (ψY.comp inc)
  let p (j : ℕ) := coeff₀ (inc (gY.coeff j))
  have hnonpositive : ∀ i, weight i ≤ 0 := by
    intro i
    have hi := hk i
    change 2 - 2 * (k i : ℤ) ≤ 0
    omega
  have heval (j : ℕ) : specialized (gY.coeff j) =
      MvPolynomial.eval₂ (algebraMap ℂ K) bulk (p j) :=
    DFunLike.congr_fun hEvaluation (inc (gY.coeff j))
  have hpositiveWeight (j : ℕ) (hj : j < dimV) (ex : IY →₀ ℕ) (hex : ex ∈ (p j).support) :
      0 < 2 * (ex none : ℤ) + ∑ i, weight i * (ex (some i) : ℤ) := by
    have hsource : (inc (gY.coeff j)).val = intrinsicG.coeff j :=
      (Polynomial.coeff_map (f := rings.finiteHomogeneous.subtype) (p := gY) j).symm.trans
        (congrArg (fun q : Polynomial CbarY => q.coeff j) hgY)
    have hcoeff := hcoeff₀ (inc (gY.coeff j))
    rw [hsource] at hcoeff
    have hcoe := congrArg (MvPowerSeries.coeff ex) hcoeff
    rw [MvPolynomial.coeff_coe] at hcoe
    have hne : MvPowerSeries.coeff ex ((intrinsicG.coeff j).coeff 0) ≠ 0 :=
      hcoe ▸ MvPolynomial.mem_support_iff.mp hex
    change 0 < 2 * (ex none : ℤ) +
      ∑ i : {i : Fin (s + 1) // m < i.val}, (2 - 2 * (k i : ℤ)) * (ex (some i) : ℤ)
    rw [hweight j ex hj hne]
    exact mul_pos (by decide) (by exact_mod_cast Nat.sub_pos_of_lt hj)
  have key : gY.map specialized = Polynomial.X ^ dimV :=
    specializeGradedCharpoly (R := ↥rings.finiteHomogeneous) (K := K)
      (U := {i : Fin (s + 1) // m < i.val})
      gY dimV hgMonic hgDegree specialized bulk hunit weight
      hnonpositive p heval hpositiveWeight
  rwa [← Polynomial.map_map] at key

end

end HodgeAtoms
