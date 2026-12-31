module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_parameter_space
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
import all HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_fiber_classes_in_qw
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.fixed_component_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.proper_pushforward_effective
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Data.Finsupp.Weight

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward
namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- An effective numerical curve class of `X`, pushed in at infinity, has lattice
coordinates `(d, 0)`, hence lies in `Q_W`. -/
theorem masterFourierBaseOrder_mem_qw
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (d : effectiveNumericalCurveClasses X.structureMap) :
    (d.val, (0 : Fin 3 → ℤ)) ∈
      (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 := by
  classical
  let W : Over S := Over.mk (C[X.over,I].blowUpπ ≫ (X.over ⊗ Pline).hom)
  let infW : X.over ⟶ W :=
    Over.homMk (g.infinityComponent.left ≫ eqToHom (masterBlowup_left X.over I)) (by
      change (g.infinityComponent.left ≫ eqToHom (masterBlowup_left X.over I)) ≫
          C[X.over,I].blowUpπ ≫ (X.over ⊗ Pline).hom = X.over.hom
      rw [Category.assoc, ← Category.assoc (eqToHom _), ← masterBlowupBlowdown_left,
        ← masterBlowup_hom]
      exact Over.w g.infinityComponent)
  haveI : IsProper (fst X.over Pline).left := by
    change IsProper (pullback.fst X.over.hom (ProjectiveSpace.toBase (Fin 2) S))
    infer_instance
  haveI : IsProper (X.over ⊗ Pline).hom := by
    rw [← Over.w (fst X.over Pline)]
    infer_instance
  haveI : IsProper C[X.over,I].blowUpπ := by
    let := LocallyOfFiniteType.isLocallyNoetherian (X.over ⊗ Pline).hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  haveI : IsProper W.hom :=
    inferInstanceAs (IsProper (C[X.over,I].blowUpπ ≫ (X.over ⊗ Pline).hom))
  haveI : IsProper infW.left := by
    have hcomp : IsProper (infW.left ≫ W.hom) := by
      rw [show infW.left ≫ W.hom = X.over.hom from Over.w infW]
      infer_instance
    exact IsProper.of_comp infW.left W.hom
  have hcoord : (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.1
        (properNumericalCurvePushforward infW.left (Over.w infW) d.val) =
      (d.val, (0 : Fin 3 → ℤ)) :=
    (kirwanFixedComponentCoordinates X.over I r hr codimension
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g).1 d.val
  have hδeff : properNumericalCurvePushforward infW.left (Over.w infW) d.val ∈
      effectiveNumericalCurveClasses (C[X.over,I].blowUpπ ≫ (X.over ⊗ Pline).hom) :=
    SourceMapInjective.properPushforward_mem_effective infW.left (Over.w infW) d.property
  exact AddSubmonoid.mem_map.mpr ⟨_, hδeff, hcoord⟩

/-- Elements of `Q_W` have zero third lattice coordinate. -/
theorem masterFourierBaseOrder_qw_snd_two
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    ∀ q ∈ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1, q.2 2 = 0 := by
  intro q hq
  obtain ⟨δ, -, hδ⟩ := AddSubmonoid.mem_map.mp hq
  have h := congrArg (fun u : N₁[X.over] × (Fin 3 → ℤ) => u.2 2)
    (coordinatesAndCurveMonomials_apply ℂ X.over I r hr codimension _ g δ)
  rw [← hδ]
  simpa using h

/-- The energy constants for the lattice functional: the exceptional-line and
outside-fibre energies, a midpoint constant between them, and the comparison of the
ordinary energy with the master effective energy. -/
theorem masterFourierBaseOrder_constants
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass (masterBlowupCentre X.over I).blowUp) :
    let Eord := masterOrdinaryEnergy X.over I r hr codimension g
      (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω
    ∃ ee ef C : ℝ, ee = Eord ⟨(0, ![0, 1, 0]), by rfl⟩ ∧
      ef = Eord ⟨(0, ![1, 0, 0]), by rfl⟩ ∧ 0 < ee ∧ ee < C ∧ C < ef ∧
      (∀ β : (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1,
        Eord ⟨β.val, masterFourierBaseOrder_qw_snd_two X I r hr codimension g β.val
          β.property⟩ =
        masterEffectiveEnergy X.over I r hr codimension g
          (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω β) ∧
      (∀ β : (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1, β ≠ 0 →
        0 < Eord ⟨β.val, masterFourierBaseOrder_qw_snd_two X I r hr codimension g β.val
          β.property⟩) ∧
      (∀ β : (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1,
        0 ≤ masterEffectiveEnergy X.over I r hr codimension g
          (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω β) ∧
      (∀ β : (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1, β ≠ 0 →
        0 < masterEffectiveEnergy X.over I r hr codimension g
          (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω β) ∧
      (∀ B : ℝ, {β : (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 |
        masterEffectiveEnergy X.over I r hr codimension g
          (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω β < B}.Finite) := by
  classical
  set lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g with hlat
  have hQW3 : ∀ q ∈ lat.2.1.1, q.2 2 = 0 :=
    masterFourierBaseOrder_qw_snd_two X I r hr codimension g
  let Eord := masterOrdinaryEnergy X.over I r hr codimension g
    (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω
  have hEeq : ∀ β : lat.2.1.1, Eord ⟨β.val, hQW3 β.val β.property⟩ =
      masterEffectiveEnergy X.over I r hr codimension g
        (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω β :=
    fun β => rfl
  have hEpos : ∀ β : lat.2.1.1, β ≠ 0 → 0 < Eord ⟨β.val, hQW3 β.val β.property⟩ := by
    intro β hβ
    rw [hEeq β]
    exact (masterEffectiveEnergy_pos_and_finite X.over I r hr codimension _ g ω).1 β hβ
  have hEnonnegM : ∀ β : lat.2.1.1, 0 ≤ masterEffectiveEnergy X.over I r hr codimension g
      (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω β := by
    intro β
    by_cases hβ : β = 0
    · rw [hβ, map_zero]
    · exact le_of_lt ((masterEffectiveEnergy_pos_and_finite X.over I r hr codimension _ g ω).1 β hβ)
  have hstrict : (0, ![1, -1, 0]) ∈ lat.2.1.1 :=
    (BlowupCoefficientRings.blowupFiberClasses_mem_qW (K := ℂ) ℂ X.over I r hr codimension
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g).1
  have hexc : (0, ![0, 1, 0]) ∈ lat.2.1.1 :=
    (BlowupCoefficientRings.blowupFiberClasses_mem_qW (K := ℂ) ℂ X.over I r hr codimension
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g).2
  let βs : lat.2.1.1 := ⟨(0, ![1, -1, 0]), hstrict⟩
  let βe : lat.2.1.1 := ⟨(0, ![0, 1, 0]), hexc⟩
  have hβs : βs ≠ 0 := by
    intro h
    exact one_ne_zero (congrArg (fun u : N₁[X.over] × (Fin 3 → ℤ) => u.2 0)
      (congrArg Subtype.val h))
  have hβe : βe ≠ 0 := by
    intro h
    exact one_ne_zero (congrArg (fun u : N₁[X.over] × (Fin 3 → ℤ) => u.2 1)
      (congrArg Subtype.val h))
  have hee_pos : 0 < Eord ⟨(0, ![0, 1, 0]), by rfl⟩ := hEpos βe hβe
  have hef_eq : Eord ⟨(0, ![1, 0, 0]), by rfl⟩ =
      Eord ⟨(0, ![1, -1, 0]), hQW3 _ hstrict⟩ + Eord ⟨(0, ![0, 1, 0]), by rfl⟩ := by
    have hsum : (⟨(0, ![1, 0, 0]), by rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) =
        ⟨(0, ![1, -1, 0]), hQW3 _ hstrict⟩ + ⟨(0, ![0, 1, 0]), hQW3 _ hexc⟩ := by
      apply Subtype.ext
      refine Prod.ext rfl ?_
      funext i
      fin_cases i <;> simp
    rw [hsum, map_add]
  have hef_pos : 0 < Eord ⟨(0, ![1, 0, 0]), by rfl⟩ := by
    rw [hef_eq]
    exact add_pos (hEpos βs hβs) hee_pos
  have hlt : Eord ⟨(0, ![0, 1, 0]), by rfl⟩ < Eord ⟨(0, ![1, 0, 0]), by rfl⟩ := by
    rw [hef_eq]
    have h := hEpos βs hβs
    linarith
  exact ⟨Eord ⟨(0, ![0, 1, 0]), by rfl⟩, Eord ⟨(0, ![1, 0, 0]), by rfl⟩,
    (Eord ⟨(0, ![0, 1, 0]), by rfl⟩ + Eord ⟨(0, ![1, 0, 0]), by rfl⟩) / 2,
    rfl, rfl, hee_pos, by linarith, by linarith, hEeq, hEpos, hEnonnegM,
    (masterEffectiveEnergy_pos_and_finite X.over I r hr codimension _ g ω).1,
    (masterEffectiveEnergy_pos_and_finite X.over I r hr codimension _ g ω).2⟩

/-- The lattice part of the base order functional: an additive real functional on the
curve lattice, nonnegative on the base chamber, positive on its nonzero elements and on
nonzero effective exponents of `X`, with finite sublevel sets in the chamber. -/
theorem exists_masterFourierBaseOrderLattice
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass (masterBlowupCentre X.over I).blowUp) :
    ∃ ρΛ : (N₁[X.over] × (Fin 3 → ℤ)) →+ ℝ,
      (∀ l, l ∈ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.2.1 →
        0 ≤ ρΛ l) ∧
      (∀ l, l ∈ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.2.1 →
        l ≠ 0 → 0 < ρΛ l) ∧
      (∀ B : ℝ, {l | l ∈ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.2.1 ∧
        ρΛ l ≤ B}.Finite) ∧
      (∀ d : effectiveNumericalCurveClasses X.structureMap, d ≠ 0 →
        0 < ρΛ (d.val, (0 : Fin 3 → ℤ))) := by
  classical
  set lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g with hlat
  have hQW3 : ∀ q ∈ lat.2.1.1, q.2 2 = 0 :=
    masterFourierBaseOrder_qw_snd_two X I r hr codimension g
  let Eord := masterOrdinaryEnergy X.over I r hr codimension g
    (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω
  obtain ⟨ee, ef, C, hee_eq, hef_eq2, -, hC1, hC2, hEeq, -, hEnonneg', -, -⟩ :=
    masterFourierBaseOrder_constants X I r hr codimension g ω
  let projΛ : (N₁[X.over] × (Fin 3 → ℤ)) →+ (N₁[X.over] × (Fin 3 → ℤ)) :=
    { toFun := fun l => (l.1, ![l.2 0, l.2 1, 0])
      map_zero' := by
        refine Prod.ext rfl ?_
        funext i
        fin_cases i <;> rfl
      map_add' := fun a b => by
        refine Prod.ext rfl ?_
        funext i
        fin_cases i <;> simp [Pi.add_apply] }
  let projHom : (N₁[X.over] × (Fin 3 → ℤ)) →+ masterOrdinaryCoordinateSubgroup N₁[X.over] :=
    projΛ.codRestrict _ (fun l => rfl)
  have hproj : ∀ l, (projHom l).val = (l.1, ![l.2 0, l.2 1, 0]) := fun l => rfl
  have hproj_of : ∀ l : N₁[X.over] × (Fin 3 → ℤ), l.2 2 = 0 → (projHom l).val = l := by
    intro l hl
    rw [hproj]
    refine Prod.ext rfl ?_
    funext i
    fin_cases i
    · rfl
    · rfl
    · simp [hl]
  let thirdHom : (N₁[X.over] × (Fin 3 → ℤ)) →+ ℤ :=
    (Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) 2).comp (AddMonoidHom.snd _ _)
  let ρΛ : (N₁[X.over] × (Fin 3 → ℤ)) →+ ℝ :=
    (Eord.comp projHom) + (AddMonoidHom.mulLeft C).comp ((Int.castAddHom ℝ).comp thirdHom)
  have hρΛ : ∀ l, ρΛ l = Eord (projHom l) + C * (l.2 2 : ℝ) := fun l => rfl
  have hρΛq : ∀ (q : N₁[X.over] × (Fin 3 → ℤ)) (hq : q ∈ lat.2.1.1),
      ρΛ q = masterEffectiveEnergy X.over I r hr codimension g
        (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω ⟨q, hq⟩ := by
    intro q hq
    rw [hρΛ, show projHom q = ⟨q, hQW3 q hq⟩ from Subtype.ext (hproj_of q (hQW3 q hq)),
      hEeq ⟨q, hq⟩]
    simp [hQW3 q hq]
  have hρΛa1 : ρΛ (0, ![1, 0, -1]) = ef - C := by
    rw [hρΛ]
    have hp : projHom (0, ![1, 0, -1]) = ⟨(0, ![1, 0, 0]), by rfl⟩ :=
      Subtype.ext (hproj _)
    rw [hp, show ((0, ![1, 0, -1]) : N₁[X.over] × (Fin 3 → ℤ)).2 2 = -1 by simp]
    simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, hef_eq2]
    ring
  have hρΛa2 : ρΛ (0, ![0, -1, 1]) = C - ee := by
    rw [hρΛ]
    have hp : projHom (0, ![0, -1, 1]) = -⟨(0, ![0, 1, 0]), by rfl⟩ := by
      apply Subtype.ext
      rw [hproj]
      refine Prod.ext rfl ?_
      funext i
      fin_cases i <;> simp
    rw [hp, map_neg,
      show ((0, ![0, -1, 1]) : N₁[X.over] × (Fin 3 → ℤ)).2 2 = 1 by simp]
    simp only [Int.cast_one, mul_one, hee_eq]
    ring
  have hCXdecomp : ∀ l ∈ lat.2.1.2.1, ∃ (q : N₁[X.over] × (Fin 3 → ℤ)) (_ : q ∈ lat.2.1.1)
      (n₁ n₂ : ℕ), l = q + n₁ • (0, ![1, 0, -1]) + n₂ • (0, ![0, -1, 1]) := by
    intro l hl
    have hl' : l ∈ lat.2.1.1 ⊔ AddSubmonoid.closure {(0, ![1, 0, -1])} ⊔
        AddSubmonoid.closure {(0, ![0, -1, 1])} := hl
    obtain ⟨y, hy, z, hz, hyz⟩ := AddSubmonoid.mem_sup.mp hl'
    obtain ⟨q, hq, w, hw, hqw⟩ := AddSubmonoid.mem_sup.mp hy
    obtain ⟨n₁, hn₁⟩ := AddSubmonoid.mem_closure_singleton.mp hw
    obtain ⟨n₂, hn₂⟩ := AddSubmonoid.mem_closure_singleton.mp hz
    exact ⟨q, hq, n₁, n₂, by rw [← hyz, ← hqw, ← hn₁, ← hn₂]⟩
  have hρΛdecomp : ∀ l ∈ lat.2.1.2.1, ∃ (q : N₁[X.over] × (Fin 3 → ℤ)) (hq : q ∈ lat.2.1.1)
      (n₁ n₂ : ℕ), ρΛ l = masterEffectiveEnergy X.over I r hr codimension g
          (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω ⟨q, hq⟩ +
        (n₁ : ℝ) * (ef - C) + (n₂ : ℝ) * (C - ee) ∧
        l = q + n₁ • (0, ![1, 0, -1]) + n₂ • (0, ![0, -1, 1]) := by
    intro l hl
    obtain ⟨q, hq, n₁, n₂, hlq⟩ := hCXdecomp l hl
    refine ⟨q, hq, n₁, n₂, ?_, hlq⟩
    rw [hlq, map_add, map_add, map_nsmul, map_nsmul, hρΛq q hq, hρΛa1, hρΛa2,
      nsmul_eq_mul, nsmul_eq_mul]
  have hρΛnn : ∀ l ∈ lat.2.1.2.1, 0 ≤ ρΛ l := by
    intro l hl
    obtain ⟨q, hq, n₁, n₂, hρ, -⟩ := hρΛdecomp l hl
    rw [hρ]
    exact add_nonneg (add_nonneg (hEnonneg' ⟨q, hq⟩)
      (mul_nonneg (Nat.cast_nonneg _) (by linarith))) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  have hρΛpos : ∀ l ∈ lat.2.1.2.1, l ≠ 0 → 0 < ρΛ l := by
    intro l hl hl0
    refine lt_of_le_of_ne (hρΛnn l hl) (Ne.symm ?_)
    intro h0
    obtain ⟨q, hq, n₁, n₂, hρ, hlq⟩ := hρΛdecomp l hl
    rw [hρ] at h0
    have ht1 : 0 ≤ (n₁ : ℝ) * (ef - C) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    have ht2 : 0 ≤ (n₂ : ℝ) * (C - ee) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    obtain ⟨h12, hn2⟩ := (add_eq_zero_iff_of_nonneg (add_nonneg (hEnonneg' ⟨q, hq⟩) ht1) ht2).mp h0
    obtain ⟨hE0, hn1⟩ := (add_eq_zero_iff_of_nonneg (hEnonneg' ⟨q, hq⟩) ht1).mp h12
    have hq0 : q = 0 := by
      by_contra hqne
      have hβ : (⟨q, hq⟩ : lat.2.1.1) ≠ 0 := fun hb => hqne (congrArg Subtype.val hb)
      exact absurd hE0 (ne_of_gt
        ((masterEffectiveEnergy_pos_and_finite X.over I r hr codimension _ g ω).1 _ hβ))
    have hn10 : n₁ = 0 := by
      have hcast : (n₁ : ℝ) = 0 := by
        rcases mul_eq_zero.mp hn1 with h | h
        · exact h
        · exact absurd h (sub_ne_zero_of_ne (ne_of_gt hC2))
      exact Nat.cast_eq_zero.mp hcast
    have hn20 : n₂ = 0 := by
      have hcast : (n₂ : ℝ) = 0 := by
        rcases mul_eq_zero.mp hn2 with h | h
        · exact h
        · exact absurd h (sub_ne_zero_of_ne (ne_of_lt hC1).symm)
      exact Nat.cast_eq_zero.mp hcast
    apply hl0
    rw [hlq, hq0, hn10, hn20]
    simp
  have hρΛfin : ∀ B : ℝ, {l | l ∈ lat.2.1.2.1 ∧ ρΛ l ≤ B}.Finite := by
    intro B
    by_cases hB : 0 ≤ B
    · set N₁ := ⌊B / (ef - C)⌋₊ + 1 with hN₁
      set N₂ := ⌊B / (C - ee)⌋₊ + 1 with hN₂
      refine (((masterEffectiveEnergy_pos_and_finite X.over I r hr codimension _ g ω).2
          (B + 1)).prod (Finset.range N₁).finite_toSet |>.prod
          (Finset.range N₂).finite_toSet).image
          (fun t : (lat.2.1.1 × ℕ) × ℕ =>
            t.1.1.val + t.1.2 • (0, ![1, 0, -1]) + t.2 • (0, ![0, -1, 1])) |>.subset ?_
      rintro l ⟨hlCX, hlB⟩
      obtain ⟨q, hq, n₁, n₂, hρ, hlq⟩ := hρΛdecomp l hlCX
      have hle : masterEffectiveEnergy X.over I r hr codimension g
            (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω ⟨q, hq⟩ +
          (n₁ : ℝ) * (ef - C) + (n₂ : ℝ) * (C - ee) ≤ B := by
        rw [← hρ]
        exact hlB
      have hE : masterEffectiveEnergy X.over I r hr codimension g
          (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω ⟨q, hq⟩ ≤ B := by
        have h1 := hEnonneg' ⟨q, hq⟩
        have h2 : 0 ≤ (n₁ : ℝ) * (ef - C) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
        have h3 : 0 ≤ (n₂ : ℝ) * (C - ee) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
        linarith
      have hn1le : (n₁ : ℝ) * (ef - C) ≤ B := by
        have h1 := hEnonneg' ⟨q, hq⟩
        have h3 : 0 ≤ (n₂ : ℝ) * (C - ee) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
        linarith
      have hn2le : (n₂ : ℝ) * (C - ee) ≤ B := by
        have h1 := hEnonneg' ⟨q, hq⟩
        have h2 : 0 ≤ (n₁ : ℝ) * (ef - C) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
        linarith
      have hn1lt : n₁ < N₁ := by
        have hpos : (0 : ℝ) < ef - C := by linarith
        have hle2 : (n₁ : ℝ) ≤ B / (ef - C) := (le_div_iff₀ hpos).mpr hn1le
        have hfloor : n₁ ≤ ⌊B / (ef - C)⌋₊ :=
          (Nat.le_floor_iff (div_nonneg hB hpos.le)).mpr hle2
        omega
      have hn2lt : n₂ < N₂ := by
        have hpos : (0 : ℝ) < C - ee := by linarith
        have hle2 : (n₂ : ℝ) ≤ B / (C - ee) := (le_div_iff₀ hpos).mpr hn2le
        have hfloor : n₂ ≤ ⌊B / (C - ee)⌋₊ :=
          (Nat.le_floor_iff (div_nonneg hB hpos.le)).mpr hle2
        omega
      refine ⟨((⟨q, hq⟩, n₁), n₂), ⟨⟨?_, Finset.mem_coe.mpr (Finset.mem_range.mpr hn1lt)⟩,
        Finset.mem_coe.mpr (Finset.mem_range.mpr hn2lt)⟩, ?_⟩
      · show masterEffectiveEnergy X.over I r hr codimension g
            (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω ⟨q, hq⟩ < B + 1
        linarith
      · exact hlq.symm
    · refine Set.finite_empty.subset ?_
      intro l hl
      exact absurd (hl.2.trans_lt (lt_of_not_ge hB)) (not_lt_of_ge (hρΛnn l hl.1))
  have hexpΛ : ∀ d : effectiveNumericalCurveClasses X.structureMap, d ≠ 0 →
      0 < ρΛ (d.val, (0 : Fin 3 → ℤ)) := by
    intro d hd
    have hmem := masterFourierBaseOrder_mem_qw X I r hr codimension g d
    have hβ : (⟨(d.val, (0 : Fin 3 → ℤ)), hmem⟩ : lat.2.1.1) ≠ 0 := by
      intro hb
      apply hd
      apply Subtype.ext
      have h2 := congrArg (fun u : N₁[X.over] × (Fin 3 → ℤ) => u.1) (congrArg Subtype.val hb)
      exact h2
    calc 0 < masterEffectiveEnergy X.over I r hr codimension g
          (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω
          ⟨(d.val, (0 : Fin 3 → ℤ)), hmem⟩ :=
        (masterEffectiveEnergy_pos_and_finite X.over I r hr codimension _ g ω).1 _ hβ
      _ = ρΛ (d.val, (0 : Fin 3 → ℤ)) := (hρΛq _ hmem).symm
  exact ⟨ρΛ, hρΛnn, hρΛpos, hρΛfin, hexpΛ⟩

/-- The bulk part of the base order functional: weighted total degree with weight
`second index + 1`, nonnegative, zero only at zero, with finite sublevel sets. -/
theorem exists_masterFourierBaseOrderBulk (N : ℕ) :
    ∃ ρM : ((Fin N ×ₗ ℕ) →₀ ℕ) →+ ℝ,
      (∀ m, 0 ≤ ρM m) ∧ (∀ m, ρM m = 0 → m = 0) ∧
      (∀ B : ℝ, {m | ρM m ≤ B}.Finite) := by
  classical
  let ρM : ((Fin N ×ₗ ℕ) →₀ ℕ) →+ ℝ :=
    { toFun := fun m => m.sum (fun j e => (e : ℝ) * ((j.2 : ℝ) + 1))
      map_zero' := by simp
      map_add' := fun m₁ m₂ => Finsupp.sum_add_index' (fun j => by simp)
        (fun j e₁ e₂ => by push_cast; ring) }
  have hρM : ∀ m, ρM m = m.sum (fun j e => (e : ℝ) * ((j.2 : ℝ) + 1)) := fun m => rfl
  have hterm_nn : ∀ (m : (Fin N ×ₗ ℕ) →₀ ℕ) (j : Fin N ×ₗ ℕ),
      0 ≤ (m j : ℝ) * ((j.2 : ℝ) + 1) := fun m j =>
    mul_nonneg (Nat.cast_nonneg _) (by have h := Nat.cast_nonneg (α := ℝ) j.2; linarith)
  have hsingle : ∀ (m : (Fin N ×ₗ ℕ) →₀ ℕ) (j : Fin N ×ₗ ℕ),
      (m j : ℝ) * ((j.2 : ℝ) + 1) ≤ ρM m := by
    intro m j
    rw [hρM]
    by_cases hj : m j = 0
    · simp only [hj, Nat.cast_zero, zero_mul]
      have hf : ∀ i ∈ m.support, 0 ≤ (m i : ℝ) * ((i.2 : ℝ) + 1) :=
        fun i _ => hterm_nn m i
      exact Finsupp.sum_nonneg hf
    · have hf : ∀ i ∈ m.support, 0 ≤ (m i : ℝ) * ((i.2 : ℝ) + 1) :=
        fun i _ => hterm_nn m i
      exact Finset.single_le_sum hf (Finsupp.mem_support_iff.mpr hj)
  refine ⟨ρM, ?_, ?_, ?_⟩
  · intro m
    rw [hρM]
    exact Finsupp.sum_nonneg (fun i _ => hterm_nn m i)
  · intro m hm
    by_contra hmne
    obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hmne (Finsupp.ext hcon)
    have hpos : 0 < (m j : ℝ) * ((j.2 : ℝ) + 1) :=
      mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj))
        (by have h := Nat.cast_nonneg (α := ℝ) j.2; linarith)
    have hle := hsingle m j
    rw [hm] at hle
    exact absurd hle (not_le_of_gt hpos)
  · intro B
    by_cases hB : 0 ≤ B
    · set K := ⌊B⌋₊ + 1 with hK
      have hfinJ : ({j : Fin N ×ₗ ℕ | j.2 < K} : Set (Fin N ×ₗ ℕ)).Finite := by
        refine ((Finset.univ ×ˢ Finset.range K).finite_toSet.image
          (fun p : Fin N × ℕ => (⟨p.1, p.2⟩ : Fin N ×ₗ ℕ))).subset ?_
        intro j hj
        exact ⟨(j.1, j.2), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hj⟩,
          rfl⟩
      haveI : Fintype {j : Fin N ×ₗ ℕ // j.2 < K} := hfinJ.fintype
      have hval : ∀ (m : (Fin N ×ₗ ℕ) →₀ ℕ), ρM m ≤ B → ∀ j, m j ≤ ⌊B⌋₊ := by
        intro m hm j
        have hc : (1 : ℝ) ≤ (j.2 : ℝ) + 1 := by
          have h := Nat.cast_nonneg (α := ℝ) j.2; linarith
        have h1 : (m j : ℝ) ≤ (m j : ℝ) * ((j.2 : ℝ) + 1) := by
          calc (m j : ℝ) = (m j : ℝ) * 1 := (mul_one _).symm
            _ ≤ (m j : ℝ) * ((j.2 : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
        have h3 : (m j : ℝ) ≤ B := h1.trans ((hsingle m j).trans hm)
        exact (Nat.le_floor_iff hB).mpr h3
      have hsupp : ∀ (m : (Fin N ×ₗ ℕ) →₀ ℕ), ρM m ≤ B → ∀ j, m j ≠ 0 → j.2 < K := by
        intro m hm j hj
        have hm1 : (1 : ℝ) ≤ (m j : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hj)
        have hcnn : (0 : ℝ) ≤ (j.2 : ℝ) + 1 := by
          have h := Nat.cast_nonneg (α := ℝ) j.2; linarith
        have h1 : (j.2 : ℝ) + 1 ≤ (m j : ℝ) * ((j.2 : ℝ) + 1) := by
          calc (j.2 : ℝ) + 1 = 1 * ((j.2 : ℝ) + 1) := (one_mul _).symm
            _ ≤ (m j : ℝ) * ((j.2 : ℝ) + 1) := mul_le_mul_of_nonneg_right hm1 hcnn
        have h2 : (j.2 : ℝ) + 1 ≤ B := h1.trans ((hsingle m j).trans hm)
        have h3 : (j.2 : ℝ) ≤ B := by linarith
        have h4 : j.2 ≤ ⌊B⌋₊ := (Nat.le_floor_iff hB).mpr h3
        omega
      refine Set.Finite.of_injOn (f := fun m (j : {j : Fin N ×ₗ ℕ // j.2 < K}) => m j.1)
        (t := {g : {j : Fin N ×ₗ ℕ // j.2 < K} → ℕ | ∀ j, g j ∈ Set.Iic ⌊B⌋₊}) ?_ ?_ ?_
      · intro m hm j
        exact hval m hm j.1
      · intro m₁ hm₁ m₂ hm₂ h
        ext j
        by_cases hj : j.2 < K
        · exact congrFun h ⟨j, hj⟩
        · have e1 : m₁ j = 0 := by
            by_contra hc
            exact hj (hsupp m₁ hm₁ j hc)
          have e2 : m₂ j = 0 := by
            by_contra hc
            exact hj (hsupp m₂ hm₂ j hc)
          rw [e1, e2]
      · exact Set.Finite.pi' (fun _ => Set.finite_Iic ⌊B⌋₊)
    · refine Set.finite_empty.subset ?_
      intro m hm
      have hnn : 0 ≤ ρM m := by
        rw [hρM]
        exact Finsupp.sum_nonneg (fun i _ => hterm_nn m i)
      exact absurd (hm.trans_lt (lt_of_not_ge hB)) (not_lt_of_ge hnn)

/-- The base order functional: an additive real functional on lattice exponents times bulk
monomials, positive on nonzero effective exponents of `X`, on the support of the primary
parameter (which vanishes at `(0, 0)`), and attaining its minimum on the support of any
family vanishing outside the base chamber. -/
theorem exists_masterFourierBaseOrder
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass (masterBlowupCentre X.over I).blowUp) (N : ℕ)
    (θ : (Fin N ×ₗ ℕ) → ℤ) (P : MasterFourierParameterSpace X I r hr codimension g θ)
    (hP0 : P.source.primary 0 0 = 0) :
    ∃ ρ : ((N₁[X.over] × (Fin 3 → ℤ)) × ((Fin N ×ₗ ℕ) →₀ ℕ)) →+ ℝ,
      (∀ d : effectiveNumericalCurveClasses X.structureMap, d ≠ 0 →
        0 < ρ ((d.val, (0 : Fin 3 → ℤ)), 0)) ∧
      (∀ (l : N₁[X.over] × (Fin 3 → ℤ)) (m : (Fin N ×ₗ ℕ) →₀ ℕ),
        P.source.primary l m ≠ 0 → 0 < ρ (l, m)) ∧
      (∀ v : (N₁[X.over] × (Fin 3 → ℤ)) → ((Fin N ×ₗ ℕ) →₀ ℕ) →
          Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ),
        (∀ l m, l ∉ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.2.1 →
          v l m = 0) →
        ∀ l m, v l m ≠ 0 → ∃ l₀ m₀, v l₀ m₀ ≠ 0 ∧
          ∀ l' m', v l' m' ≠ 0 → ρ (l₀, m₀) ≤ ρ (l', m')) ∧
      (∀ B : ℝ, {p : (N₁[X.over] × (Fin 3 → ℤ)) × ((Fin N ×ₗ ℕ) →₀ ℕ) |
        p.1 ∈ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.2.1 ∧
        ρ p ≤ B}.Finite) := by
  classical
  obtain ⟨ρΛ, hΛnn, hΛpos, hΛfin, hexpΛ⟩ :=
    exists_masterFourierBaseOrderLattice X I r hr codimension g ω
  obtain ⟨ρM, hMnn, hM0, hMfin⟩ := exists_masterFourierBaseOrderBulk N
  let ρ : ((N₁[X.over] × (Fin 3 → ℤ)) × ((Fin N ×ₗ ℕ) →₀ ℕ)) →+ ℝ :=
    (ρΛ.comp (AddMonoidHom.fst _ _)) + (ρM.comp (AddMonoidHom.snd _ _))
  have hρ : ∀ (l : N₁[X.over] × (Fin 3 → ℤ)) (m : (Fin N ×ₗ ℕ) →₀ ℕ),
      ρ (l, m) = ρΛ l + ρM m := fun l m => rfl
  refine ⟨ρ, ?_, ?_, ?_, ?_⟩
  · intro d hd
    rw [hρ]
    simp only [map_zero, add_zero]
    exact hexpΛ d hd
  · intro l m hm
    have hlCX : l ∈ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.2.1 := by
      by_contra hl
      exact hm ((P.source.support l m (Or.inl hl)).1)
    rw [hρ]
    have hnn : 0 ≤ ρΛ l + ρM m := add_nonneg (hΛnn l hlCX) (hMnn m)
    refine lt_of_le_of_ne hnn (Ne.symm ?_)
    intro h0
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (hΛnn l hlCX) (hMnn m)).mp h0
    have hl0 : l = 0 := by
      by_contra hc
      exact absurd h1 (ne_of_gt (hΛpos l hlCX hc))
    have hm0 : m = 0 := hM0 m h2
    rw [hl0, hm0] at hm
    exact hm hP0
  · intro v hv l m hvm
    have hfinS : {p : (N₁[X.over] × (Fin 3 → ℤ)) × ((Fin N ×ₗ ℕ) →₀ ℕ) |
        v p.1 p.2 ≠ 0 ∧ ρ p ≤ ρ (l, m)}.Finite := by
      refine ((hΛfin (ρ (l, m))).prod (hMfin (ρ (l, m)))).subset ?_
      rintro ⟨l', m'⟩ ⟨hvne, hle⟩
      have hl'C : l' ∈ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.2.1 := by
        by_contra hc
        exact hvne (hv l' m' hc)
      rw [hρ] at hle
      constructor
      · refine ⟨hl'C, ?_⟩
        have hnn := hMnn m'
        linarith
      · show ρM m' ≤ ρ (l, m)
        have hnn := hΛnn l' hl'C
        linarith
    obtain ⟨⟨l₀, m₀⟩, hp0, hmin⟩ := Finset.exists_min_image hfinS.toFinset (fun p => ρ p)
      ⟨(l, m), by rw [Set.Finite.mem_toFinset]; exact ⟨hvm, le_refl _⟩⟩
    refine ⟨l₀, m₀, ?_, ?_⟩
    · have h := hp0
      rw [Set.Finite.mem_toFinset] at h
      exact h.1
    · intro l' m' hvne
      by_cases hle : ρ (l', m') ≤ ρ (l, m)
      · exact hmin (l', m') (by rw [Set.Finite.mem_toFinset]; exact ⟨hvne, hle⟩)
      · have hp0le : ρ (l₀, m₀) ≤ ρ (l, m) := by
          have h := hp0
          rw [Set.Finite.mem_toFinset] at h
          exact h.2
        linarith
  · intro B
    refine ((hΛfin B).prod (hMfin B)).subset ?_
    rintro ⟨l', m'⟩ ⟨hl'C, hlB⟩
    rw [hρ] at hlB
    constructor
    · refine ⟨hl'C, ?_⟩
      have hnn := hMnn m'
      linarith
    · show ρM m' ≤ B
      have hnn := hΛnn l' hl'C
      linarith


end HodgeAtoms
