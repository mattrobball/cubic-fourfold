module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_statement.admissible_series
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_statement.admissible_series
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_statement.admissible_series_coordinates
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_statement.admissible_series_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_statement.admissible_series_all
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_statement.admissible_series_all
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_pullback.bulk_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_pullback.admissible_point.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_pullback.curves_Blowup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_pullback.curves_X
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_pullback.curves_Center
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.graded_series_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.zfree_limit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_statement.actual_structure.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.blowup_target_completion_wt_facts

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry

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
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Hℂ[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n

section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis

variable (X Z : SmoothProjectiveComplexVariety)
  (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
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
  (db : {a : ℕ // 0 < a} → ℕ)

local notation "𝔸[" l "," hl "," lt "," hlt "]" => (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr
  hcodim (standardProjectiveLineScalingAction Base) g ω l hl lt hlt db).2.2.2.1

local notation "X̃" => smoothCenterBlowupVariety X I r hr hcodim

/-- The coordinates of a presentation of the center operators, with the curve classes read in
the target completion. -/
private theorem exists_target_coordinates
    (ℓX : ((oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
        (Fin 3 → ℤ)) →+ ℝ)
    (hℓX : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.2.1, x ≠ 0 → 0 < ℓX x)
    (ℓXt : ((oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
        (Fin 3 → ℤ)) →+ ℝ)
    (hℓXt : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.2.2, x ≠ 0 → 0 < ℓXt x)
    (AZ : InvertibleSheaf Z.scheme) (hAZ : IsAmple Z.scheme AZ)
    (LZ : ℕ) (φZ : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
    (eC : Fin (LZ + 1) → ℕ) (hφZ : ∀ i, ∃ a, φZ i = DirectSum.of _ (eC i) a)
    (hunitZ : φZ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Z.over))))
    (jZ : Fin (LZ + 1) → {a : ℕ // 0 < a}) (hjZ : Function.Injective jZ)
    (hdZ : ∀ i, db (jZ i) = eC i)
    (τA : TopologicalSpace (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.1)
    (z a : (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.1)
    (Q : (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.1 →
      (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.1)
    (b : {k : ℕ // 0 < k} → (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.1)
    (hpres : CenterLaurentOperatorsPresented X Z I eZ r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω N hN AZ hAZ LZ φZ eC hφZ hunitZ
      db jZ hjZ hdZ ℓX hℓX ℓXt hℓXt τA z a Q b) :
    ∃ (τ : TopologicalSpace 𝔸[ℓX,hℓX,ℓXt,hℓXt]) (z a : 𝔸[ℓX,hℓX,ℓXt,hℓXt])
      (Q : (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω db).1 → 𝔸[ℓX,hℓX,ℓXt,hℓXt]),
      LaurentConeBulkCoordinatesOn (if Even (r : ℤ) then (-2 : ℤ) else -1)
        (blowupLaurent ℂ (r : ℤ))
        (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
          (standardProjectiveLineScalingAction Base) g ω db).1
        (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
          (standardProjectiveLineScalingAction Base) g ω db).2.1
        (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
          (standardProjectiveLineScalingAction Base) g ω db).2.2.1 db
        (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
          (standardProjectiveLineScalingAction Base) g ω db).2.2.2
        𝔸[ℓX,hℓX,ℓXt,hℓXt] τ z a Q b :=
  ⟨τA, z, a, Q, (blowupTargetCompletion_wt_facts X Z I eZ r hr hcodim g ω N hN
    ℓX hℓX ℓXt hℓXt db AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ τA z a Q b hpres).2⟩

attribute [local irreducible] blowupTargetCompletion

local notation "Tc" => (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) g ω db)

open Classical in
/-- `exists_hasBulkSeries_of_homogeneous` for an isomorphism of algebra objects: with the
isomorphism as the variable, Lean never compares the ring structures of the two sides. -/
private theorem exists_hasBulkSeries_of_iso
    {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : @ConeBulkCompletionData ℂ _ laur.carrier laur.commRing laur.algebra
      laur.grading M _ degM wt d)
    {A : AlgCat ℂ} :
    letI := laur.commRing
    letI := laur.algebra
    ∀ (e : A ≅ coneBulkCompletedAlgebra data)
      (grading : ℤ × ZMod 2 → Submodule ℂ A) (𝒜 : ZMod 2 → Submodule ℂ A) (F : ℕ → Ideal A),
      IsActualConeBulkStructure data e.toAlgEquiv grading 𝒜 F →
      du ≠ 0 →
      (∀ β : M, β ≠ 0 → 0 < wt β) → (∀ B : ℝ, {β : M | wt β < B}.Finite) →
      {K : Type} → [Fintype K] → (τIndex : K ↪ {a : ℕ // 0 < a}) →
      (δ : K → ℕ) → (∀ i, d (τIndex i) = δ i) → (stride : ℤ) →
      {I : Type} → (u : I → M → (K →₀ ℕ) → ℤ → ℂ) → (q : I → ℕ) →
      (∀ i β n k, (∀ j, Odd (δ j) → n j ≤ 1) → u i β n k ≠ 0 →
        degM β + du * (stride * k) +
            n.sum (fun j m => (m : ℤ) * (2 - (δ j : ℤ))) = 2 - (q i : ℤ) ∧
          n.sum (fun j m => (m : ZMod 2) * (δ j : ZMod 2)) = (q i : ZMod 2)) →
      ∃ t : I → A,
        (∀ i, HasBulkSeries laur data τIndex stride (u i) (e.toAlgEquiv (t i))) ∧
        (∀ i, t i ∈ grading (2 - (q i : ℤ), (q i : ZMod 2))) := by
  letI := laur.commRing
  letI := laur.algebra
  intro e grading 𝒜 F hG
  exact exists_hasBulkSeries_of_homogeneous laur data e.toAlgEquiv grading 𝒜 F hG

/-- `isConeBulkCoefficientLimit_blowupLaurentZFree_of_hasBulkSeries` for an isomorphism of
algebra objects. -/
private theorem isConeBulkCoefficientLimit_of_hasBulkSeries_iso
    (r : ℤ) {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ} :
    letI := (blowupLaurent ℂ r).commRing
    letI := (blowupLaurent ℂ r).algebra
    ∀ (data : ConeBulkCompletionData ℂ (blowupLaurent ℂ r).carrier
        (blowupLaurent ℂ r).grading M degM wt d)
      {A : AlgCat ℂ} (e : A ≅ coneBulkCompletedAlgebra data)
      {K : Type} [Fintype K] (τIndex : K ↪ {a : ℕ // 0 < a}) (stride : ℤ)
      (u : M → (K →₀ ℕ) → ℤ → ℂ) (x : A),
      HasBulkSeries (blowupLaurent ℂ r) data τIndex stride u (e.toAlgEquiv x) →
      IsConeBulkCoefficientLimit data e.toAlgEquiv (blowupLaurentZFree ℂ r) x := by
  intro data A e K _ τIndex stride u x h
  exact isConeBulkCoefficientLimit_blowupLaurentZFree_of_hasBulkSeries
    r data e.toAlgEquiv τIndex stride u x h

set_option cleanup.letToHave false in
/-- Homogeneous base and center series and a homogeneous blowup frame give all the
admissible parameters of the finite slice. -/
theorem hasAdmissibleSeries_of_slice_degrees
    {K IX IZ J : Type} [Fintype K] [Fintype IX] [Fintype IZ]
    (τIndex : K ↪ {a : ℕ // 0 < a}) (stride : ℤ)
    (basisT : K → Hℂ[X̃]) (basisX : IX → Hℂ[X]) (basisZ : IZ → Hℂ[Z])
    (uX : IX → (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db).1 → (K →₀ ℕ) → ℤ → ℂ)
    (uZ : J → IZ → (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db).1 → (K →₀ ℕ) → ℤ → ℂ)
    (δ : K → ℕ) (qX : IX → ℕ) (qZ : IZ → ℕ)
    (hδ : ∀ i, db (τIndex i) = δ i)
    (hbT : ∀ i q, q ≠ δ i → (basisT i) q = 0)
    (hbX : ∀ i q, q ≠ qX i → (basisX i) q = 0)
    (hbZ : ∀ i q, q ≠ qZ i → (basisZ i) q = 0)
    (huX : ∀ i β (n : K →₀ ℕ) k, (∀ j, Odd (δ j) → n j ≤ 1) → uX i β n k ≠ 0 →
      Tc.2.1 β + (if Even (r : ℤ) then (-2 : ℤ) else -1) * (stride * k) +
          n.sum (fun j m => (m : ℤ) * (2 - (δ j : ℤ))) = 2 - (qX i : ℤ) ∧
        n.sum (fun j m => (m : ZMod 2) * (δ j : ZMod 2)) = (qX i : ZMod 2))
    (huZ : ∀ l i β (n : K →₀ ℕ) k, (∀ j, Odd (δ j) → n j ≤ 1) → uZ l i β n k ≠ 0 →
      Tc.2.1 β + (if Even (r : ℤ) then (-2 : ℤ) else -1) * (stride * k) +
          n.sum (fun j m => (m : ℤ) * (2 - (δ j : ℤ))) = 2 - (qZ i : ℤ) ∧
        n.sum (fun j m => (m : ZMod 2) * (δ j : ZMod 2)) = (qZ i : ZMod 2)) :
    HasAdmissibleSeries X Z I eZ r hr hcodim g ω N hN db τIndex stride
      basisT basisX basisZ uX uZ := by
  classical
  unfold HasAdmissibleSeries
  intro ℓX hℓX hiX ℓXt hℓXt hiXt grading instG instS 𝒜 instP F hStruct τ z a Q b
  unfold HasAdmissibleSeriesForCoordinates
  intro AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
    LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ hpres
  have hG := (isActualBlowupTargetStructure_iff X I r hr hcodim g ω db
    ℓX hℓX ℓXt hℓXt).mp hStruct
  letI := (blowupLaurent ℂ (r : ℤ)).commRing
  letI := (blowupLaurent ℂ (r : ℤ)).algebra
  let iA := eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)
  have hw := blowupTargetCompletion_weight_bounds (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω db
  have hn : (if Even (r : ℤ) then (-2 : ℤ) else -1) ≠ 0 := by split <;> decide
  obtain ⟨tX, htX, hgX⟩ := exists_hasBulkSeries_of_iso (blowupLaurent ℂ (r : ℤ))
    Tc.2.2.2 iA grading 𝒜 F hG hn hw.1 hw.2 τIndex δ hδ stride uX qX huX
  choose tZ htZ hgZ using fun l => exists_hasBulkSeries_of_iso
    (blowupLaurent ℂ (r : ℤ)) Tc.2.2.2 iA grading 𝒜 F hG hn hw.1 hw.2 τIndex δ hδ stride
    (uZ l) qZ (huZ l)
  unfold HasAdmissibleSeriesAt
  refine ⟨tX, tZ, htX, htZ, ?_, ?_, ?_⟩
  · have hc := blowupCurveImages_degree_finite X I r hr hcodim g ω ℓX hℓX hiX ℓXt hℓXt hiXt db
      AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt hG
    have hF := IsLaurentCoefficientMap.ofBlowup (Z := Z) (eZ := eZ) (g := g) (ω := ω) (N := N)
      (hN := hN) (ℓX := ℓX) (hℓX := hℓX) (hiX := hiX) (ℓXt := ℓXt)
      (hℓXt := hℓXt) (hiXt := hiXt) (d := db)
      AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt
    refine admissiblePoint_of_bulkCoordinates X Z I eZ r hr hcodim g ω N hN
      ℓX hℓX hiX ℓXt hℓXt hiXt db hG (Y := X̃) (E := AXt) (hE := hAXt) (L := LXt)
      (φ := φXt) (deg := eXt) (hφ := hφXt) (hunit := hunitXt) hF
      basisT δ hbT b ?_ τIndex hδ (hc 0).1 (fun m n => (hc n).2 m)
    exact exists_target_coordinates X Z I eZ r hr hcodim g ω N hN db
      ℓX hℓX ℓXt hℓXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ τ z a Q b hpres
  · have hc := baseCurveImages_finite X I r hr hcodim g ω ℓX hℓX hiX ℓXt hℓXt hiXt db
      AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt hG
    have hF := IsLaurentCoefficientMap.ofX (Z := Z) (eZ := eZ) (g := g) (ω := ω) (N := N)
      (hN := hN) (ℓX := ℓX) (hℓX := hℓX) (hiX := hiX) (ℓXt := ℓXt)
      (hℓXt := hℓXt) (hiXt := hiXt) (d := db)
      AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt
    refine admissiblePoint_of_homogeneous_zfree X Z I eZ r hr hcodim g ω N hN
      ℓX hℓX hiX ℓXt hℓXt hiXt db hG (Y := X) (E := AX) (hE := hAX) (L := LX)
      (φ := φX) (deg := eX) (hφ := hφX) (hunit := hunitX) hF
      basisX qX hbX tX ?_ ?_ hc.1 hc.2
    · intro i
      rw [Int.cast_natCast]
      exact hgX i
    · exact fun i => isConeBulkCoefficientLimit_of_hasBulkSeries_iso
        (r : ℤ) Tc.2.2.2 iA τIndex stride (uX i) (tX i) (htX i)
  · intro l
    have hc := centerCurveImages_finite X Z I eZ r hr hcodim g ω N hN ℓX hℓX ℓXt hℓXt db
      AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ hG
    refine admissiblePoint_of_homogeneous_zfree X Z I eZ r hr hcodim g ω N hN
      ℓX hℓX hiX ℓXt hℓXt hiXt db hG
      (IsLaurentCoefficientMap.ofCenter AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ)
      basisZ qZ hbZ (tZ l) ?_ ?_ hc.1 hc.2
    · intro i
      rw [Int.cast_natCast]
      exact hgZ l i
    · exact fun i => isConeBulkCoefficientLimit_of_hasBulkSeries_iso
        (r : ℤ) Tc.2.2.2 iA τIndex stride (uZ l i) (tZ l i) (htZ l i)

end

end HodgeAtoms
