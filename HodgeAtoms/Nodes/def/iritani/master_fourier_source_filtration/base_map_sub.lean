module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_fiber_classes_in_qw
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
public import Mathlib.Data.Fin.VecNotation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.api
import Mathlib.Analysis.Complex.Polynomial.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.chamber_generators.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- The first component of the blowup substitution: `(a, (u, v, w)) ↦ (a, (u, v + w, 0))`. -/
theorem blowupSubstitution_fst_apply {A : Type} [AddCommGroup A] (s : ℕ)
    (l : A × (Fin 3 → ℤ)) :
    (blowupSubstitutionCoordinates A s).1 l = (l.1, ![l.2 0, l.2 1 + l.2 2, 0]) := by
  rfl

/-- The second component of the blowup substitution: `(a, (u, v, w)) ↦ s * w`. -/
theorem blowupSubstitution_snd_apply {A : Type} [AddCommGroup A] (s : ℕ)
    (l : A × (Fin 3 → ℤ)) :
    (blowupSubstitutionCoordinates A s).2 l = (s : ℤ) * l.2 2 := by
  rfl

/-- The pair of substitution components determines the lattice element when `s ≠ 0`. -/
theorem blowupSubstitution_pair_injective {A : Type} [AddCommGroup A] (s : ℕ)
    (hs : (s : ℤ) ≠ 0) :
    Function.Injective (fun l : A × (Fin 3 → ℤ) =>
      (((blowupSubstitutionCoordinates A s).1 l,
        (blowupSubstitutionCoordinates A s).2 l) : (A × (Fin 3 → ℤ)) × ℤ)) := by
  intro a b h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [blowupSubstitution_fst_apply] at h1
  simp only [blowupSubstitution_snd_apply] at h2
  obtain ⟨hfst, hvec⟩ := Prod.mk.injEq .. |>.mp h1
  have h0 : a.2 0 = b.2 0 := by simpa using congrFun hvec 0
  have h1' : a.2 1 + a.2 2 = b.2 1 + b.2 2 := by simpa using congrFun hvec 1
  have h2' : a.2 2 = b.2 2 := mul_left_cancel₀ hs h2
  have h1'' : a.2 1 = b.2 1 := by omega
  apply Prod.ext hfst
  funext i
  fin_cases i
  · exact h0
  · exact h1''
  · exact h2'

/-- The integer cast of Iritani's ramification index. -/
theorem ramificationIndex_natCast (r : ℤ) (hr : 2 ≤ r) :
    ((ramificationIndex r hr : ℕ) : ℤ) = if Even r then r - 1 else 2 * (r - 1) := by
  by_cases h : Even r
  · unfold ramificationIndex
    rw [ite_eq_left h, ite_eq_left h]
    exact Int.toNat_of_nonneg (by omega)
  · unfold ramificationIndex
    rw [ite_eq_right h, ite_eq_right h]
    exact Int.toNat_of_nonneg (by omega)

/-- The first component of the substitution maps the base chamber monoid `C_X` into `Q_W`. -/
theorem blowupSubstitution_fst_mem_qw_of_mem_cx
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (s : ℕ) (l : N₁[X.over] × (Fin 3 → ℤ))
    (hl : l ∈ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.2.1) :
    (blowupSubstitutionCoordinates N₁[X.over] s).1 l ∈
      (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 := by
  classical
  set lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g with hlat
  set QW := lat.2.1.1 with hQW
  set CX := lat.2.1.2.1 with hCX
  have hQW3 : ∀ q ∈ QW, q.2 2 = 0 := by
    intro q hq
    obtain ⟨δ, -, hδ⟩ := AddSubmonoid.mem_map.mp hq
    have h := congrArg (fun u : N₁[X.over] × (Fin 3 → ℤ) => u.2 2)
      (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.coordinatesAndCurveMonomials_apply
        ℂ X.over I r hr codimension _ g δ)
    rw [← hδ]
    simpa using h
  have hsubQ : ∀ q ∈ QW, (blowupSubstitutionCoordinates N₁[X.over] s).1 q = q := by
    intro q hq
    rw [blowupSubstitution_fst_apply]
    refine Prod.ext rfl ?_
    funext i
    fin_cases i
    · rfl
    · simp [hQW3 q hq]
    · simp [hQW3 q hq]
  have hdecomp : ∃ (q : N₁[X.over] × (Fin 3 → ℤ)) (_ : q ∈ QW) (n₁ n₂ : ℕ),
      l = q + n₁ • (0, ![1, 0, -1]) + n₂ • (0, ![0, -1, 1]) := by
    have hl' : l ∈ QW ⊔ AddSubmonoid.closure {(0, ![1, 0, -1])} ⊔
        AddSubmonoid.closure {(0, ![0, -1, 1])} := hl
    obtain ⟨y, hy, z, hz, hyz⟩ := AddSubmonoid.mem_sup.mp hl'
    obtain ⟨q, hq, w, hw, hqw⟩ := AddSubmonoid.mem_sup.mp hy
    obtain ⟨n₁, hn₁⟩ := AddSubmonoid.mem_closure_singleton.mp hw
    obtain ⟨n₂, hn₂⟩ := AddSubmonoid.mem_closure_singleton.mp hz
    exact ⟨q, hq, n₁, n₂, by rw [← hyz, ← hqw, ← hn₁, ← hn₂]⟩
  obtain ⟨q, hq, n₁, n₂, rfl⟩ := hdecomp
  have ha1 : (blowupSubstitutionCoordinates N₁[X.over] s).1 (0, ![1, 0, -1]) =
      (0, ![1, -1, 0]) := by
    rw [blowupSubstitution_fst_apply]
    apply Prod.ext rfl
    funext i
    fin_cases i <;> rfl
  have ha1mem : (0, ![1, -1, 0]) ∈ QW :=
    (BlowupCoefficientRings.blowupFiberClasses_mem_qW (K := ℂ) ℂ X.over I r hr codimension
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g).1
  have ha2 : (blowupSubstitutionCoordinates N₁[X.over] s).1 (0, ![0, -1, 1]) = 0 := by
    rw [blowupSubstitution_fst_apply]
    refine Prod.ext rfl ?_
    funext i
    fin_cases i <;> rfl
  rw [map_add, map_add, map_nsmul, map_nsmul, hsubQ q hq, ha1, ha2, smul_zero]
  exact add_mem (add_mem hq (nsmul_mem ha1mem n₁)) (zero_mem _)

/-- The weight is preserved by the substitution, with the Laurent degree of the second
component. -/
theorem weight_blowupSubstitution
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (l : N₁[X.over] × (Fin 3 → ℤ)) :
    let wt := (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2
    let s := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
    wt ((blowupSubstitutionCoordinates N₁[X.over] s).1 l) +
        (blowupSubstitutionCoordinates N₁[X.over] s).2 l *
          (if Even (r : ℤ) then -2 else -1) = wt l := by
  classical
  intro wt s
  have hgen := equivariantCurveLattice_chamber_generators ℂ X.over I r hr codimension _ g
  have hS : wt (0, ![0, 0, 1]) = 2 := hgen.1
  have hq : wt (0, ![0, 1, -1]) = 2 * ((r : ℤ) - 1) := hgen.2.1
  have hdiff1 : ((0, ![0, 1, -1]) : N₁[X.over] × (Fin 3 → ℤ)) =
      (0, ![0, 1, 0]) - (0, ![0, 0, 1]) := by
    refine Prod.ext rfl ?_
    funext i
    fin_cases i <;> simp
  have hy : wt (0, ![0, 1, 0]) = 2 * (r : ℤ) := by
    have h := congrArg wt hdiff1
    rw [map_sub] at h
    rw [hq, hS] at h
    linarith
  have hdiff2 : ((0, ![0, -1, 1]) : N₁[X.over] × (Fin 3 → ℤ)) =
      (0, ![0, 0, 1]) - (0, ![0, 1, 0]) := by
    refine Prod.ext rfl ?_
    funext i
    fin_cases i <;> simp
  have ha2 : wt (0, ![0, -1, 1]) = 2 - 2 * (r : ℤ) := by
    have h := congrArg wt hdiff2
    rw [map_sub, hS, hy] at h
    exact h
  have hsub1 : (blowupSubstitutionCoordinates N₁[X.over] s).1 l =
      l - (l.2 2) • (0, ![0, -1, 1]) := by
    rw [blowupSubstitution_fst_apply]
    refine Prod.ext ?_ ?_
    · simp [zsmul_zero]
    · funext i
      fin_cases i <;> simp
  have hwt1 : wt ((blowupSubstitutionCoordinates N₁[X.over] s).1 l) =
      wt l - (l.2 2) * (2 - 2 * (r : ℤ)) := by
    rw [hsub1, map_sub, map_zsmul, ha2, zsmul_eq_mul, Int.cast_id]
  have hs : ((s : ℕ) : ℤ) = if Even (r : ℤ) then (r : ℤ) - 1 else 2 * ((r : ℤ) - 1) :=
    ramificationIndex_natCast (r : ℤ) (by exact_mod_cast hr)
  rw [hwt1, blowupSubstitution_snd_apply, hs]
  by_cases he : Even (r : ℤ) <;> simp [he] <;> ring

end HodgeAtoms
