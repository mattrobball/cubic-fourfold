module

public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.bulk_split

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.inverse_kernel_reduction
public import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
public import HodgeAtoms.Nodes.«def».iritani.master_blowup_ample_divisor
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.api
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.api
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
public import Mathlib.Data.Set.Finite.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Index" => {a : ℕ // 0 < a}
local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "BulkMonomial[" degree "]" =>
  (({a : Index // Even (degree a)} →₀ ℕ) × Finset {a : Index // Odd (degree a)})

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧ ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

/-- The master-curve coordinate of an effective class determines the class. -/
theorem seidelEffectiveCoordinate_injective (d₁ d₂ : D[X, I])
    (h : (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d₁).val =
      (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d₂).val) :
    d₁ = d₂ := by
  apply masterEffectiveOrdinaryCoordinate_injective X I r hr hcodim g
  apply Subtype.ext
  exact AddEquiv.injective _ h

/-- The master-curve coordinate of an effective class is additive. -/
theorem seidelEffectiveCoordinate_add (d₁ d₂ : D[X, I]) :
    (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g (d₁ + d₂)).val =
      (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d₁).val +
      (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d₂).val := by
  rw [masterEffectiveOrdinaryCoordinate_add X I r hr hcodim g d₁ d₂]
  have hval : (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d₁ +
        masterEffectiveOrdinaryCoordinate X I r hr hcodim g d₂).val =
      (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d₁).val +
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d₂).val := rfl
  rw [hval, map_add]

/-- The split set of a master-curve coordinate is finite. Either no effective class has the
coordinate of the target (the split set is empty), or it is contained in the effective
curve antidiagonal of that coordinate, which is finite by the ample energy. -/
theorem seidelEffectiveCurveSplit_finite (q : MasterCurveCoordinate N₁[X.over]) :
    Set.Finite {p : D[X, I] × D[X, I] |
      (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
          (masterEffectiveOrdinaryCoordinate X I r hr hcodim g p.1).val +
        (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
          (masterEffectiveOrdinaryCoordinate X I r hr hcodim g p.2).val = q} := by
  classical
  by_cases hex : ∃ e₀ : D[X, I],
      (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g e₀).val = q
  · obtain ⟨e₀, he₀⟩ := hex
    have hscheme : (W[X, I]).scheme = (masterBlowupCentre X.over I).blowUp :=
      (rfl : (W[X, I]).scheme = (masterBlowup X.over I).left).trans (masterBlowup_left X.over I)
    have hω : AmpleRealDivisorClass (W[X, I]).scheme :=
      hscheme.symm ▸ Classical.choice (masterBlowup_exists_ample X.over I).2
    letI : Finset.HasAntidiagonal (D[X, I]) :=
      effectiveCurveAntidiagonal (W[X, I]).structureMap hω
    have hsub : {p : D[X, I] × D[X, I] |
        (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
            (masterEffectiveOrdinaryCoordinate X I r hr hcodim g p.1).val +
          (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
            (masterEffectiveOrdinaryCoordinate X I r hr hcodim g p.2).val = q} ⊆
        ↑(Finset.antidiagonal e₀) := by
      rintro ⟨d₁, d₂⟩ hp
      rw [Finset.mem_coe, Finset.mem_antidiagonal]
      have hcoord : (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
          (masterEffectiveOrdinaryCoordinate X I r hr hcodim g (d₁ + d₂)).val =
          (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
            (masterEffectiveOrdinaryCoordinate X I r hr hcodim g e₀).val := by
        rw [seidelEffectiveCoordinate_add X I r hr hcodim g d₁ d₂]
        exact hp.trans he₀.symm
      exact seidelEffectiveCoordinate_injective X I r hr hcodim g (d₁ + d₂) e₀ hcoord
    exact Set.Finite.subset (Finset.antidiagonal e₀).finite_toSet hsub
  · apply Set.Finite.subset Set.finite_empty
    rintro ⟨d₁, d₂⟩ hp
    exact hex ⟨d₁ + d₂, by
      rw [seidelEffectiveCoordinate_add X I r hr hcodim g d₁ d₂]
      exact hp⟩

/-- The index set of summands of the localization formula is finite: the bulk coordinates
split the total multi-index through the finsupp antidiagonal, and the curve coordinates
split the total master-curve coordinate through the effective curve antidiagonal. -/
theorem seidelTermsIndex_finite (degree : Index → ℕ)
    (mb : BulkMonomial[degree]) (q : MasterCurveCoordinate N₁[X.over]) :
    Set.Finite {t : (BulkMonomial[degree] × BulkMonomial[degree]) × (D[X, I] × D[X, I]) |
      bulkIndexExponent (d := degree) t.1.1 + bulkIndexExponent (d := degree) t.1.2 =
          bulkIndexExponent (d := degree) mb ∧
        (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
            (masterEffectiveOrdinaryCoordinate X I r hr hcodim g t.2.1).val +
          (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
            (masterEffectiveOrdinaryCoordinate X I r hr hcodim g t.2.2).val = q} := by
  have hbulk := seidelBulkSplit_finite degree mb
  have hcurve := seidelEffectiveCurveSplit_finite X I r hr hcodim g q
  have hinj : Function.Injective
      (fun t : (BulkMonomial[degree] × BulkMonomial[degree]) × (D[X, I] × D[X, I]) => (t.1, t.2)) := by
    intro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    rfl
  refine Set.Finite.subset
    (Set.Finite.preimage hinj.injOn (Set.Finite.prod hbulk hcurve)) ?_
  rintro ⟨⟨b₁, b₂⟩, ⟨d₁, d₂⟩⟩ ht
  exact ⟨ht.1, ht.2⟩

/-- If `f t = 0` off a finite set, then the support of `f` is finite. -/
theorem support_finite_of_apply_eq_zero_of_not_mem {ι A : Type*} [Zero A]
    (f : ι → A) (Sf : Set ι) (hf : ∀ t, t ∉ Sf → f t = 0) (hS : Sf.Finite) :
    (Function.support f).Finite :=
  Set.Finite.subset hS fun t ht => by
    by_contra h
    exact ht (hf t h)

/-- The index set of the summands of the localization formula for one fixed component is
finite, in the form of the support of its `terms` function. This is the
`(∀ j, (Function.support (terms j)).Finite)` clause of the localization formula: a summand is
nonzero only when the bulk exponents split the total exponent and the curve coordinates split
`d - δ j`; both splittings are finite. -/
@[blueprint "HodgeAtoms.seidelPairingLocalizationFormulaTermsIndexFinite"]
theorem seidelPairingLocalizationFormulaTermsIndexFinite (degree : Index → ℕ)
    (mb : BulkMonomial[degree]) (q : MasterCurveCoordinate N₁[X.over]) :
    Set.Finite {t : (BulkMonomial[degree] × BulkMonomial[degree]) × (D[X, I] × D[X, I]) |
      bulkIndexExponent (d := degree) t.1.1 + bulkIndexExponent (d := degree) t.1.2 =
          bulkIndexExponent (d := degree) mb ∧
        (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
            (masterEffectiveOrdinaryCoordinate X I r hr hcodim g t.2.1).val +
          (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
            (masterEffectiveOrdinaryCoordinate X I r hr hcodim g t.2.2).val = q} :=
  seidelTermsIndex_finite X I r hr hcodim g degree mb q

end HodgeAtoms
