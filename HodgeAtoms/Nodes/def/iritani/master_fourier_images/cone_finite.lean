module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
public import HodgeAtoms.Nodes.«def».iritani.master_blowup_ample_divisor
public import HodgeAtoms.Nodes.def.iritani.master_blowup_stable_map_target
public import HodgeAtoms.Nodes.«def».iritani.master_ordinary_curve_coord_surjective
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_curve_coordinate_injective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_fiber_classes_in_qw
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.cone_finite_abstract
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.BlowupCoefficientRings

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I

local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- The first chamber cone of the master lattice is the effective monoid together
with the two generators `(0, ![1, 0, -1])` and `(0, ![0, -1, 1])`. -/
theorem fourierInputCX_eq
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.2.1 =
      (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 ⊔
        AddSubmonoid.closure {(0, ![1, 0, -1])} ⊔
        AddSubmonoid.closure {(0, ![0, -1, 1])} := rfl

/-- The second chamber cone of the master lattice is the effective monoid together
with the two generators `(0, ![0, 1, -1])` and `(0, ![0, 0, 1])`. -/
theorem fourierInputCt_eq
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.2.2 =
      (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 ⊔
        AddSubmonoid.closure {(0, ![0, 1, -1])} ⊔
        AddSubmonoid.closure {(0, ![0, 0, 1])} := rfl

/-- The ample-energy functional for the first chamber cone: there is an additive
real functional on the master lattice, nonnegative on `QW` and on `CX`, whose
strict sublevel sets along `coord` are finite, and `coord` is additive and
lands in `QW`. -/
theorem fourierInputEnergyX_exists
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let QW := lat.2.1.1
    let CX := lat.2.1.2.1
    let Ct := lat.2.1.2.2
    let coord (d : D) : Λ := lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)
    ∃ Φ : Λ →+ ℝ, (∀ q ∈ QW, 0 ≤ Φ q) ∧ (∀ c ∈ CX, 0 ≤ Φ c) ∧
      (∀ d : D, coord d ∈ QW) ∧ (∀ a b : D, coord (a + b) = coord a + coord b) ∧
      ∀ B : ℝ, {d : D | Φ (coord d) < B}.Finite := by
  classical
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
  let Λ := N₁[X.over] × (Fin 3 → ℤ)
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  let QW : AddSubmonoid Λ := lat.2.1.1
  let CX : AddSubmonoid Λ := lat.2.1.2.1
  let Ct : AddSubmonoid Λ := lat.2.1.2.2
  let coord : D → Λ := fun d => lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)
  obtain ⟨ω⟩ := (masterBlowup_exists_ample X.over I).2
  have hsurj := masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g
  have hEff := masterEffectiveEnergy_pos_and_finite X.over I r hr codimension _ g ω
  let Φ0 : masterOrdinaryCoordinateSubgroup N₁[X.over] →+ ℝ :=
    masterOrdinaryEnergy X.over I r hr codimension g hsurj ω
  let πXraw : Λ →+ Λ :=
    { toFun := fun l => (l.1, ![l.2 0 + l.2 2, l.2 1, 0])
      map_zero' := by
        ext
        · rfl
        · rename_i i; fin_cases i <;> simp
      map_add' := fun a b => by
        obtain ⟨a1, a2⟩ := a
        obtain ⟨b1, b2⟩ := b
        refine Prod.ext rfl ?_
        funext i
        fin_cases i
        · show (a2 0 + b2 0) + (a2 2 + b2 2) = (a2 0 + a2 2) + (b2 0 + b2 2)
          ring
        · rfl
        · rfl }
  let ΦX : Λ →+ ℝ := Φ0.comp (πXraw.codRestrict (masterOrdinaryCoordinateSubgroup N₁[X.over]) (fun l => rfl))
  have hΦX_apply : ∀ l : Λ, ΦX l = Φ0 ⟨πXraw l, rfl⟩ := fun l => rfl
  have hQW_z2 : ∀ q ∈ QW, q.2 2 = 0 := by
    rintro q ⟨δ, _, hδ⟩
    change q.2 2 = 0
    rw [← hδ]
    rfl
  have hπX_QW : ∀ q ∈ QW, πXraw q = q := by
    intro q hq
    have hz := hQW_z2 q hq
    ext
    · rfl
    · rename_i i; fin_cases i <;> simp [πXraw, hz]
  have hΦX_of_mem : ∀ {q : Λ} (hq : q ∈ QW),
      ΦX q = masterEffectiveEnergy X.over I r hr codimension g hsurj ω ⟨q, hq⟩ := by
    intro q hq
    rw [hΦX_apply,
      show Φ0 ⟨πXraw q, rfl⟩ = Φ0 ⟨q, hQW_z2 q hq⟩ from
        congrArg Φ0 (Subtype.ext (hπX_QW q hq)),
      show Φ0 ⟨q, hQW_z2 q hq⟩ =
          Φ0 (masterEffectiveToOrdinary X.over I r hr codimension g ⟨q, hq⟩) from
        congrArg Φ0 (Subtype.ext
          (masterEffectiveToOrdinary_val X.over I r hr codimension g ⟨q, hq⟩).symm)]
    exact (masterEffectiveEnergy_eq_masterOrdinaryEnergy X.over I r hr codimension g hsurj ω ⟨q, hq⟩).symm
  have hΦXnn_QW : ∀ q ∈ QW, 0 ≤ ΦX q := by
    intro q hq
    rw [hΦX_of_mem hq]
    by_cases h0 : (⟨q, hq⟩ : QW) = 0
    · rw [h0, map_zero]
    · exact (hEff.1 ⟨q, hq⟩ h0).le
  -- Coordinates of classes in D, their additivity, and finite sublevels.
  have hcoord_mem_D : ∀ d : D, coord d ∈ QW :=
    fun d => ⟨masterBlowupCurveEquiv X.over I d.val,
      masterBlowupCurveEquiv_mem_effective X.over I d.property, rfl⟩
  have hcoord_add : ∀ a b : D, coord (a + b) = coord a + coord b := by
    intro a b
    show lat.1.2.1 (masterBlowupCurveEquiv X.over I (a + b).val) =
      lat.1.2.1 (masterBlowupCurveEquiv X.over I a.val) + lat.1.2.1 (masterBlowupCurveEquiv X.over I b.val)
    rw [AddSubmonoid.coe_add, map_add, map_add]
  have hinj : Function.Injective lat.1.2.1 :=
    BlowupCoefficientRings.blowupCurveCoordinate_injective ℂ X.over I r hr codimension _ g
  have hfinX : ∀ B : ℝ, {d : D | ΦX (coord d) < B}.Finite := by
    intro B
    refine Set.Finite.of_injOn
      (f := fun d : D => (⟨coord d, hcoord_mem_D d⟩ : QW))
      (t := {β : QW | masterEffectiveEnergy X.over I r hr codimension g hsurj ω β < B}) ?_ ?_ (hEff.2 B)
    · intro d hd
      have hd' : ΦX (coord d) < B := hd
      rw [hΦX_of_mem (hcoord_mem_D d)] at hd'
      exact hd'
    · intro a _ b _ hab
      apply Subtype.ext
      apply (masterBlowupCurveEquiv X.over I).injective
      apply hinj
      exact congrArg Subtype.val hab
  have hFib := BlowupCoefficientRings.blowupFiberClasses_mem_qW ℂ X.over I r hr codimension _ g
  have hΦX_g1 : ΦX (0, ![1, 0, -1]) = 0 := by
    have hπ : πXraw (0, ![1, 0, -1]) = 0 := by
      ext
      · rfl
      · rename_i i; fin_cases i <;> simp [πXraw]
    have hπ0 : (⟨πXraw (0, ![1, 0, -1]), by rfl⟩ :
        masterOrdinaryCoordinateSubgroup N₁[X.over]) = 0 := Subtype.ext hπ
    exact (hΦX_apply _).trans ((congrArg Φ0 hπ0).trans (map_zero Φ0))
  have hΦX_g2nn : 0 ≤ ΦX (0, ![0, -1, 1]) := by
    have hπ : πXraw (0, ![0, -1, 1]) = (0, ![1, -1, 0]) := by
      ext
      · rfl
      · rename_i i; fin_cases i <;> simp [πXraw]
    have hfiber : ΦX (0, ![1, -1, 0]) = Φ0 ⟨(0, ![1, -1, 0]), by rfl⟩ := by
      rw [hΦX_apply]
      exact congrArg Φ0 (Subtype.ext (hπX_QW _ hFib.1))
    have h1 : ΦX (0, ![0, -1, 1]) = ΦX (0, ![1, -1, 0]) :=
      (hΦX_apply _).trans
        ((congrArg Φ0 (Subtype.ext hπ)).trans hfiber.symm)
    rw [h1]
    exact hΦXnn_QW _ hFib.1
  have hCX_decomp : ∀ c ∈ CX, ∃ q ∈ QW, ∃ a b : ℕ,
      c = q + (a : ℤ) • (0, ![1, 0, -1]) + (b : ℤ) • (0, ![0, -1, 1]) := by
    intro c hc
    have hc' : c ∈ lat.2.1.2.1 := hc
    rw [fourierInputCX_eq X I r hr codimension g] at hc'
    obtain ⟨u, hu, v, hv, rfl⟩ := AddSubmonoid.mem_sup.mp hc'
    obtain ⟨q, hq, w₁, hw₁, rfl⟩ := AddSubmonoid.mem_sup.mp hu
    obtain ⟨a, rfl⟩ := AddSubmonoid.mem_closure_singleton.mp hw₁
    obtain ⟨b, rfl⟩ := AddSubmonoid.mem_closure_singleton.mp hv
    exact ⟨q, hq, a, b, by rw [natCast_zsmul, natCast_zsmul]⟩
  have hΦXnn_CX : ∀ c ∈ CX, 0 ≤ ΦX c := by
    intro c hc
    obtain ⟨q, hq, a, b, rfl⟩ := hCX_decomp c hc
    rw [map_add, map_add, map_zsmul, map_zsmul, hΦX_g1]
    have h1 := hΦXnn_QW q hq
    have h2 : (0 : ℝ) ≤ (b : ℤ) • ΦX (0, ![0, -1, 1]) := by
      rw [zsmul_eq_mul]
      exact mul_nonneg (by exact_mod_cast Nat.zero_le b) hΦX_g2nn
    simp only [zsmul_zero, add_zero] at *
    linarith
  exact ⟨ΦX, hΦXnn_QW, hΦXnn_CX, hcoord_mem_D, hcoord_add, hfinX⟩

/-- The ample-energy functional for the second chamber cone: there is an additive
real functional on the master lattice, nonnegative on `Ct`, whose strict
sublevel sets along `coord` are finite. -/
theorem fourierInputEnergyT_exists
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let QW := lat.2.1.1
    let CX := lat.2.1.2.1
    let Ct := lat.2.1.2.2
    let coord (d : D) : Λ := lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)
    ∃ Φ : Λ →+ ℝ, (∀ c ∈ Ct, 0 ≤ Φ c) ∧ ∀ B : ℝ, {d : D | Φ (coord d) < B}.Finite := by
  classical
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
  let Λ := N₁[X.over] × (Fin 3 → ℤ)
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  let QW : AddSubmonoid Λ := lat.2.1.1
  let CX : AddSubmonoid Λ := lat.2.1.2.1
  let Ct : AddSubmonoid Λ := lat.2.1.2.2
  let coord : D → Λ := fun d => lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)
  obtain ⟨ω⟩ := (masterBlowup_exists_ample X.over I).2
  have hsurj := masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g
  have hEff := masterEffectiveEnergy_pos_and_finite X.over I r hr codimension _ g ω
  let Φ0 : masterOrdinaryCoordinateSubgroup N₁[X.over] →+ ℝ :=
    masterOrdinaryEnergy X.over I r hr codimension g hsurj ω
  let πTraw : Λ →+ Λ :=
    { toFun := fun l => (l.1, ![l.2 0, l.2 1 + l.2 2, 0])
      map_zero' := by
        ext
        · rfl
        · rename_i i; fin_cases i <;> simp
      map_add' := fun a b => by
        obtain ⟨a1, a2⟩ := a
        obtain ⟨b1, b2⟩ := b
        refine Prod.ext rfl ?_
        funext i
        fin_cases i
        · rfl
        · show (a2 1 + b2 1) + (a2 2 + b2 2) = (a2 1 + a2 2) + (b2 1 + b2 2)
          ring
        · rfl }
  let ΦT : Λ →+ ℝ := Φ0.comp (πTraw.codRestrict (masterOrdinaryCoordinateSubgroup N₁[X.over]) (fun l => rfl))
  have hΦT_apply : ∀ l : Λ, ΦT l = Φ0 ⟨πTraw l, rfl⟩ := fun l => rfl
  have hQW_z2 : ∀ q ∈ QW, q.2 2 = 0 := by
    rintro q ⟨δ, _, hδ⟩
    change q.2 2 = 0
    rw [← hδ]
    rfl
  have hπT_QW : ∀ q ∈ QW, πTraw q = q := by
    intro q hq
    have hz := hQW_z2 q hq
    ext
    · rfl
    · rename_i i; fin_cases i <;> simp [πTraw, hz]
  have hΦT_of_mem : ∀ {q : Λ} (hq : q ∈ QW),
      ΦT q = masterEffectiveEnergy X.over I r hr codimension g hsurj ω ⟨q, hq⟩ := by
    intro q hq
    rw [hΦT_apply,
      show Φ0 ⟨πTraw q, rfl⟩ = Φ0 ⟨q, hQW_z2 q hq⟩ from
        congrArg Φ0 (Subtype.ext (hπT_QW q hq)),
      show Φ0 ⟨q, hQW_z2 q hq⟩ =
          Φ0 (masterEffectiveToOrdinary X.over I r hr codimension g ⟨q, hq⟩) from
        congrArg Φ0 (Subtype.ext
          (masterEffectiveToOrdinary_val X.over I r hr codimension g ⟨q, hq⟩).symm)]
    exact (masterEffectiveEnergy_eq_masterOrdinaryEnergy X.over I r hr codimension g hsurj ω ⟨q, hq⟩).symm
  have hΦTnn_QW : ∀ q ∈ QW, 0 ≤ ΦT q := by
    intro q hq
    rw [hΦT_of_mem hq]
    by_cases h0 : (⟨q, hq⟩ : QW) = 0
    · rw [h0, map_zero]
    · exact (hEff.1 ⟨q, hq⟩ h0).le
  -- Coordinates of classes in D, their additivity, and finite sublevels.
  have hcoord_mem_D : ∀ d : D, coord d ∈ QW :=
    fun d => ⟨masterBlowupCurveEquiv X.over I d.val,
      masterBlowupCurveEquiv_mem_effective X.over I d.property, rfl⟩
  have hcoord_add : ∀ a b : D, coord (a + b) = coord a + coord b := by
    intro a b
    show lat.1.2.1 (masterBlowupCurveEquiv X.over I (a + b).val) =
      lat.1.2.1 (masterBlowupCurveEquiv X.over I a.val) + lat.1.2.1 (masterBlowupCurveEquiv X.over I b.val)
    rw [AddSubmonoid.coe_add, map_add, map_add]
  have hinj : Function.Injective lat.1.2.1 :=
    BlowupCoefficientRings.blowupCurveCoordinate_injective ℂ X.over I r hr codimension _ g
  have hfinT : ∀ B : ℝ, {d : D | ΦT (coord d) < B}.Finite := by
    intro B
    refine Set.Finite.of_injOn
      (f := fun d : D => (⟨coord d, hcoord_mem_D d⟩ : QW))
      (t := {β : QW | masterEffectiveEnergy X.over I r hr codimension g hsurj ω β < B}) ?_ ?_ (hEff.2 B)
    · intro d hd
      have hd' : ΦT (coord d) < B := hd
      rw [hΦT_of_mem (hcoord_mem_D d)] at hd'
      exact hd'
    · intro a _ b _ hab
      apply Subtype.ext
      apply (masterBlowupCurveEquiv X.over I).injective
      apply hinj
      exact congrArg Subtype.val hab
  have hFib := BlowupCoefficientRings.blowupFiberClasses_mem_qW ℂ X.over I r hr codimension _ g
  have hΦT_q : ΦT (0, ![0, 1, -1]) = 0 := by
    have hπ : πTraw (0, ![0, 1, -1]) = 0 := by
      ext
      · rfl
      · rename_i i; fin_cases i <;> simp [πTraw]
    have hπ0 : (⟨πTraw (0, ![0, 1, -1]), by rfl⟩ :
        masterOrdinaryCoordinateSubgroup N₁[X.over]) = 0 := Subtype.ext hπ
    exact (hΦT_apply _).trans ((congrArg Φ0 hπ0).trans (map_zero Φ0))
  have hΦT_Snn : 0 ≤ ΦT (0, ![0, 0, 1]) := by
    have hπ : πTraw (0, ![0, 0, 1]) = (0, ![0, 1, 0]) := by
      ext
      · rfl
      · rename_i i; fin_cases i <;> simp [πTraw]
    have hfiber : ΦT (0, ![0, 1, 0]) = Φ0 ⟨(0, ![0, 1, 0]), by rfl⟩ := by
      rw [hΦT_apply]
      exact congrArg Φ0 (Subtype.ext (hπT_QW _ hFib.2))
    have h1 : ΦT (0, ![0, 0, 1]) = ΦT (0, ![0, 1, 0]) :=
      (hΦT_apply _).trans
        ((congrArg Φ0 (Subtype.ext hπ)).trans hfiber.symm)
    rw [h1]
    exact hΦTnn_QW _ hFib.2
  have hCt_decomp : ∀ c ∈ Ct, ∃ q ∈ QW, ∃ a b : ℕ,
      c = q + (a : ℤ) • (0, ![0, 1, -1]) + (b : ℤ) • (0, ![0, 0, 1]) := by
    intro c hc
    have hc' : c ∈ lat.2.1.2.2 := hc
    rw [fourierInputCt_eq X I r hr codimension g] at hc'
    obtain ⟨u, hu, v, hv, rfl⟩ := AddSubmonoid.mem_sup.mp hc'
    obtain ⟨q, hq, w₁, hw₁, rfl⟩ := AddSubmonoid.mem_sup.mp hu
    obtain ⟨a, rfl⟩ := AddSubmonoid.mem_closure_singleton.mp hw₁
    obtain ⟨b, rfl⟩ := AddSubmonoid.mem_closure_singleton.mp hv
    exact ⟨q, hq, a, b, by rw [natCast_zsmul, natCast_zsmul]⟩
  have hΦTnn_Ct : ∀ c ∈ Ct, 0 ≤ ΦT c := by
    intro c hc
    obtain ⟨q, hq, a, b, rfl⟩ := hCt_decomp c hc
    rw [map_add, map_add, map_zsmul, map_zsmul, hΦT_q]
    have h1 := hΦTnn_QW q hq
    have h2 : (0 : ℝ) ≤ (b : ℤ) • ΦT (0, ![0, 0, 1]) := by
      rw [zsmul_eq_mul]
      exact mul_nonneg (by exact_mod_cast Nat.zero_le b) hΦT_Snn
    simp only [zsmul_zero, add_zero] at *
    linarith
  exact ⟨ΦT, hΦTnn_Ct, hfinT⟩

/-- Finiteness below the chamber cones of the master lattice: for every exponent
`l`, only finitely many effective curve classes of the master blowup have
`l - coord d` in `CX`, in `Ct`, or in `QW`, and every effective class has only
finitely many decompositions as a sum of two effective classes. -/
theorem fourierInputConeFinite_and_antidiagonal
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let QW := lat.2.1.1
    let CX := lat.2.1.2.1
    let Ct := lat.2.1.2.2
    let coord (d : D) : Λ := lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)
    ∀ l : Λ, {d : D | l - coord d ∈ CX}.Finite ∧ {d : D | l - coord d ∈ Ct}.Finite ∧
      {d : D | l - coord d ∈ QW}.Finite ∧ ∀ d : D, {p : D × D | p.1 + p.2 = d}.Finite := by
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
  let Λ := N₁[X.over] × (Fin 3 → ℤ)
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  let QW : AddSubmonoid Λ := lat.2.1.1
  let CX : AddSubmonoid Λ := lat.2.1.2.1
  let Ct : AddSubmonoid Λ := lat.2.1.2.2
  let coord : D → Λ := fun d => lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)
  obtain ⟨ΦX, hΦXnn_QW, hΦXnn_CX, hcoord_mem_D, hcoord_add, hfinX⟩ :=
    fourierInputEnergyX_exists X I r hr codimension g
  obtain ⟨ΦT, hΦTnn_Ct, hfinT⟩ := fourierInputEnergyT_exists X I r hr codimension g
  refine fun l => ⟨finite_sub_mem_cone_of_energy hΦXnn_CX hfinX l,
    finite_sub_mem_cone_of_energy hΦTnn_Ct hfinT l,
    finite_sub_mem_cone_of_energy hΦXnn_QW hfinX l,
    fun d => finite_antidiagonal_of_energy (fun h => Subtype.ext (add_left_cancel (congrArg Subtype.val h))) hcoord_add
      (fun e => hΦXnn_QW _ (hcoord_mem_D e)) hfinX d⟩

end HodgeAtoms
