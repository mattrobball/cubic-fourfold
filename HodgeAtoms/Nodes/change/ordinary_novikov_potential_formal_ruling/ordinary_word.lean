module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Ring.Parity
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
public import Mathlib.Data.ZMod.Basic
public import HodgeAtoms.Nodes.change.ordinary_novikov_descendant_potential
public import TauCeti.RingTheory.NovikovSeries.TopologicalRing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.energy_completion_and_character_derivation.character_derivation_public.finiteDegreeSubalgebra.membership.api
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse.supercommutative_ring
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.words
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.perm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_string.three
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.dual_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.koszul_swap
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.cohomology_cup_algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading.api
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Int.Parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.energy_data
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.novikov_admissible
import HodgeAtoms.Nodes.change.ordinary_novikov_descendant_potential.api
import HodgeAtoms.Nodes.change.ordinary_rational_descendant_potential_coefficient.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.formula.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_dilaton
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_string
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.degree_zero_three_marked_cotangent_trivial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ample_degree_represented
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
import TauCeti.Data.List.OfFn
import Batteries.Data.List.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.BigOperators

public section

namespace HodgeAtoms.FormalRuling
open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Complementary degree blocks and the graded transpose rule pass to an inverse. -/
theorem inverse_degree_sign {K : Type*} [Field K] (G D : Matrix I I K)
    (h : D * G = 1) (deg : I → ℕ) (N : ℕ)
    (hd : ∀ i j, G i j ≠ 0 → deg i + deg j = 2 * N)
    (hs : ∀ i j, G j i = (if Odd (deg i) ∧ Odd (deg j) then (-1 : K) else 1) * G i j) :
    (∀ i j, D i j ≠ 0 → deg i + deg j = 2 * N) ∧
    (∀ i j, D i j = (if Odd (deg i) ∧ Odd (deg j) then (-1 : K) else 1) * D j i) := by
  have h' : G * D = 1 := mul_eq_one_comm.mp h
  have hdD : ∀ i j, D i j ≠ 0 → deg i + deg j = 2 * N := by
    intro i j hij
    let p (a : I) : K := if deg a = deg j then 1 else 0
    let q (a : I) : K := if deg a + deg j = 2 * N then 1 else 0
    have hp : diagonal p * G = G * diagonal q := by
      ext a b
      rw [diagonal_mul, mul_diagonal]
      by_cases hab : G a b = 0
      · rw [hab, mul_zero, zero_mul]
      have hab' := hd a b hab
      have heq : deg a = deg j ↔ deg b + deg j = 2 * N := by omega
      simp only [p, q, heq, mul_comm]
    have hq : D * diagonal p = diagonal q * D := by
      calc
        _ = D * (diagonal p * G) * D := by rw [mul_assoc D, mul_assoc, h', mul_one]
        _ = _ := by rw [hp, ← mul_assoc, h, one_mul]
    have ht := congrArg (fun M : Matrix I I K => M i j) hq
    change (D * diagonal p) i j = (diagonal q * D) i j at ht
    rw [mul_diagonal, diagonal_mul] at ht
    by_contra hn
    exact hij (by simpa [p, q, hn] using ht)
  refine ⟨hdD, ?_⟩
  · let s (a : I) : K := if Odd (deg a) then -1 else 1
    have ht : Gᵀ = diagonal s * G := by
      ext i j
      rw [transpose_apply, diagonal_mul, hs]
      by_cases hij : G i j = 0
      · rw [hij, mul_zero, mul_zero]
      have he := hd i j hij
      have he' : Odd (deg i) ↔ Odd (deg j) := by simp only [Nat.odd_iff]; omega
      simp only [s, he', and_self]
    have hu : Dᵀ * diagonal s = D := by
      calc
        _ = Dᵀ * (diagonal s * G) * D := by rw [mul_assoc Dᵀ, mul_assoc, h', mul_one]
        _ = D := by rw [← ht, ← transpose_mul, h', transpose_one, one_mul]
    intro i j
    have hh := congrArg (fun M : Matrix I I K => M i j) hu.symm
    change D i j = (Dᵀ * diagonal s) i j at hh
    rw [hh, mul_diagonal, transpose_apply, mul_comm]
    by_cases hji : D j i = 0
    · rw [hji, mul_zero, mul_zero]
    have hdeg := hdD j i hji
    have he' : Odd (deg i) ↔ Odd (deg j) := by simp only [Nat.odd_iff]; omega
    simp only [s, he', and_self]

/-- The rational left dual basis gives the rows of the inverse Gram matrix.
After scalar extension its columns define the required complex equivalence. -/
theorem rational_dual_matrix {V : Type*} [AddCommGroup V] [Module ℚ V]
    (B : LinearMap.BilinForm ℚ V) (hB : B.Nondegenerate)
    (b : Module.Basis I ℚ V) (G : Matrix I I ℚ)
    (hG : ∀ i j, G i j = B (b i) (b j)) :
    ∃ (D : Matrix I I ℚ) (dual : (I → ℂ) ≃ₗ[ℂ] (I → ℂ)),
      D * G = 1 ∧ (∀ i j, dual (Pi.single i 1) j = (D j i : ℂ)) ∧
      (∀ i j, ∑ k, (G j k : ℂ) * dual (Pi.single i 1) k = if j = i then 1 else 0) := by
  let d := B.dualBasis hB b
  let D : Matrix I I ℚ := Matrix.of fun i j => b.repr (d i) j
  have h : D * G = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have he := congrArg (fun v => B v (b j)) (b.sum_repr (d i))
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at he
    simp only [D, Matrix.of_apply, hG]
    rw [he]
    simpa only [eq_comm] using LinearMap.BilinForm.apply_dualBasis_left hB b i j
  let F : Matrix I I ℚ →+* Matrix I I ℂ := (Rat.castHom ℂ).mapMatrix
  have h₁ : F D * F G = 1 := by rw [← map_mul, h, map_one]
  have h₂ : F G * F D = 1 := mul_eq_one_comm.mp h₁
  let dual : (I → ℂ) ≃ₗ[ℂ] (I → ℂ) := LinearEquiv.ofLinearMap (F D).mulVecLin (F G).mulVecLin
    (by rw [← Matrix.mulVecLin_mul, h₁, Matrix.mulVecLin_one])
    (by rw [← Matrix.mulVecLin_mul, h₂, Matrix.mulVecLin_one])
  have hc (i j : I) : dual (Pi.single i 1) j = (D j i : ℂ) := by
    change ((F D) *ᵥ Pi.single i 1) j = _
    rw [Matrix.mulVec_single_one]
    rfl
  refine ⟨D, dual, h, hc, fun i j => ?_⟩
  simp only [hc]
  change (∑ k, F G j k * F D k i) = _
  rw [← Matrix.mul_apply, h₂, Matrix.one_apply]

end HodgeAtoms.FormalRuling

namespace HodgeAtoms.FormalRuling
open AlgebraicGeometry

variable (Y : SmoothProjectiveComplexVariety)
local notation "V" => OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ
local notation "P" => Prod.snd (descendantCorrelators Y 3 (fun _ => 0)) 0

/-- Interchange adjacent entries of a homogeneous primary triple in degree zero. -/
theorem primary_swap (u : Fin 3 → V) (r : Fin 3 → ℕ)
    (hu : ∀ i, ∃ c, u i = DirectSum.of _ (r i) c) (i j : Fin 3) (h : j.val = i.val + 1) :
    P (u ∘ Equiv.swap i j) =
      (if Odd (r i) ∧ Odd (r j) then (-1 : ℚ) else 1) * P u := by
  choose a ha using hu
  have he := descendantCorrelators_two_perm_homogeneous Y 3 0 (Equiv.swap i j) r a
  rw [bulkKoszulSign_swap_adjacent _ i j h] at he
  simp only [← ha, Int.odd_natCast, apply_ite Int.cast, Int.cast_neg, Int.cast_one,
    smul_eq_mul] at he
  exact he

/-- The three-point pairing is unchanged when the unit moves from last to first,
and obeys the Koszul rule on the other two entries. -/
theorem primary_unit_rotation (x y : V) (p q : ℕ)
    (hx : ∃ c, x = DirectSum.of _ p c) (hy : ∃ c, y = DirectSum.of _ q c) :
    P ![x,y,1] = P ![1,x,y] ∧
    P ![y,x,1] = (if Odd p ∧ Odd q then (-1 : ℚ) else 1) * P ![x,y,1] := by
  have hu : ∃ c, (1 : V) = DirectSum.of _ 0 c :=
    ⟨_, (singularCohomologyCupAlgebra (TopCat.of (ComplexPoint Y.over)) ℚ).2.1⟩
  have hxy : ∀ i : Fin 3, ∃ c, (![x,y,1] : Fin 3 → V) i = DirectSum.of _ (![p,q,0] i) c := by
    intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hu
  have hx1 : ∀ i : Fin 3, ∃ c, (![x,1,y] : Fin 3 → V) i = DirectSum.of _ (![p,0,q] i) c := by
    intro i
    fin_cases i
    · exact hx
    · exact hu
    · exact hy
  have h₁ := primary_swap Y _ _ hxy 1 2 rfl
  have h₂ := primary_swap Y _ _ hx1 0 1 rfl
  have h₃ := primary_swap Y _ _ hxy 0 1 rfl
  have e₁ : (![x,y,1] : Fin 3 → V) ∘ Equiv.swap 1 2 = ![x,1,y] := by
    funext i; fin_cases i <;> rfl
  have e₂ : (![x,1,y] : Fin 3 → V) ∘ Equiv.swap 0 1 = ![1,x,y] := by
    funext i; fin_cases i <;> rfl
  have e₃ : (![x,y,1] : Fin 3 → V) ∘ Equiv.swap 0 1 = ![y,x,1] := by
    funext i; fin_cases i <;> rfl
  rw [e₁] at h₁
  rw [e₂] at h₂
  rw [e₃] at h₃
  simp at h₁ h₂
  exact ⟨h₁.symm.trans h₂.symm, h₃⟩

/-- A nonzero three-point pairing forces complementary degrees. -/
theorem primary_complementary (N : ℕ) [SmoothOfRelativeDimension N Y.over.hom]
    (x y : V) (p q : ℕ)
    (hx : ∃ c, x = DirectSum.of _ p c) (hy : ∃ c, y = DirectSum.of _ q c)
    (hne : P ![x,y,1] ≠ 0) : p + q = 2 * N := by
  have hxy : ∀ i : Fin 3, ∃ c, (![x,y,1] : Fin 3 → V) i = DirectSum.of _ (![p,q,0] i) c := by
    intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact ⟨_, (singularCohomologyCupAlgebra (TopCat.of (ComplexPoint Y.over)) ℚ).2.1⟩
  choose a ha using hxy
  have hs : SmoothOfRelativeDimension N Y.structureMap := ‹SmoothOfRelativeDimension N Y.over.hom›
  have hp : IsProper (Y.over.left ↘ Spec (.of ℂ)) := (inferInstance : IsProper Y.over.hom)
  have hs' : SmoothOfRelativeDimension N (Y.over.left ↘ Spec (.of ℂ)) := hs
  by_contra h
  apply hne
  rw [funext ha]
  apply descendantCorrelators_eq_zero_of_homogeneous_degree Y N 3 (fun _ => 0) 0 ![p,q,0] a
  have h0 := actualNovikovGrading_eq_two_mul_numericalTangentFirstChernDegree Y.over N 0
  rw [map_zero] at h0
  simp [Fin.sum_univ_three]
  omega

/-- The three-point Gram matrix in a homogeneous basis comes from a perfect
rational pairing. -/
theorem primary_perfect {I : Type} (b : I → V) (deg : I → ℕ)
    (hb : ∀ i, ∃ c, b i = DirectSum.of _ (deg i) c) :
    ∃ B : LinearMap.BilinForm ℚ V, B.Nondegenerate ∧
      ∀ i j, P ![b i, b j, 1] = B (b i) (b j) := by
  have aux {L : V →ₗ[ℚ] ℚ} {B : LinearMap.BilinForm ℚ V}
      (hp : ∀ x y, L (x * y) = B x y)
      (hn : (∀ x : V, (∀ y, L (x * y) = 0) → x = 0) ∧
        (∀ y : V, (∀ x, L (x * y) = 0) → y = 0))
      (hu : ∀ x y : V, P ![1,x,y] = L (x * y)) :
      ∃ D : LinearMap.BilinForm ℚ V, D.Nondegenerate ∧
        ∀ i j, P ![b i, b j, 1] = D (b i) (b j) := by
    refine ⟨B, ⟨?_, ?_⟩, ?_⟩
    · exact fun x hx => hn.1 x fun y => (hp x y).trans (hx y)
    · exact fun y hy => hn.2 y fun x => (hp x y).trans (hy x)
    · intro i j
      rw [(primary_unit_rotation Y _ _ _ _ (hb i) (hb j)).1, hu, hp]
  refine aux (integral_mul_eq_chosenPoincarePairing Y) (integral_mul_nondegenerate Y) ?_
  intro x y
  have he : (![1,x,y] : Fin 3 → V) =
      Fin.cons 1 (Fin.cons x (Fin.cons y Fin.elim0)) := by
    funext k; fin_cases k <;> rfl
  rw [descendantNumericalCorrelator_zero, he]
  exact descendantStringThree Y x y

/-- A complex inverse to the primary pairing with rational entries, complementary
degrees, and graded symmetry, in the conventions of the residue. -/
theorem ordinary_dual (N : ℕ) [SmoothOfRelativeDimension N Y.over.hom]
    {I : Type} [Fintype I] [LinearOrder I] (b : Module.Basis I ℚ V) (deg : I → ℕ)
    (hb : ∀ i, ∃ c, b i = DirectSum.of _ (deg i) c) :
    ∃ (D : Matrix I I ℚ) (dual : (I → ℂ) ≃ₗ[ℂ] (I → ℂ)),
      D * Matrix.of (fun i j => P ![b i, b j, 1]) = 1 ∧
      (∀ i j, dual (Pi.single i 1) j = (D j i : ℂ)) ∧
      (∀ i j, ∑ k, (P ![b j, b k, 1] : ℂ) * dual (Pi.single i 1) k =
        if j = i then 1 else 0) ∧
      (∀ i j, dual (Pi.single i 1) j ≠ 0 → deg i + deg j = 2 * N) ∧
      (∀ i j, dual (Pi.single i 1) j =
        (-1 : ℂ) ^ ((deg i : ZMod 2).val * (deg j : ZMod 2).val) * dual (Pi.single j 1) i) := by
  let G := Matrix.of fun i j => P ![b i,b j,1]
  obtain ⟨B, hB, hG⟩ := primary_perfect Y b deg hb
  obtain ⟨D, dual, h, hc, hi⟩ := rational_dual_matrix B hB b G hG
  obtain ⟨hd, hs⟩ := inverse_degree_sign G D h deg N
    (fun i j => primary_complementary Y N _ _ _ _ (hb i) (hb j))
    (fun i j => (primary_unit_rotation Y _ _ _ _ (hb i) (hb j)).2)
  refine ⟨D, dual, h, hc, hi, ?_, ?_⟩
  · intro i j hij
    rw [hc] at hij
    rw [add_comm]
    exact hd j i fun he => hij (by rw [he, Rat.cast_zero])
  · intro i j
    rw [hc, hc, hs j i, Rat.cast_mul, ZMod.val_natCast, ZMod.val_natCast]
    have hp (n : ℕ) : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hp (deg i) with hi | hi <;> rcases hp (deg j) with hj | hj <;>
      simp [Nat.odd_iff, hi, hj]

/-- The unit index in a homogeneous rational basis has degree zero. -/
theorem ordinary_unit_degree {I : Type} (b : Module.Basis I ℚ V) (deg : I → ℕ)
    (hb : ∀ i, ∃ c, b i = DirectSum.of _ (deg i) c) (one : I) (hone : b one = 1) :
    deg one = 0 := by
  by_contra h
  apply b.ne_zero one
  obtain ⟨c, hc⟩ := hb one
  have hu : ∃ a, (1 : V) = DirectSum.of _ 0 a :=
    ⟨_, (singularCohomologyCupAlgebra (TopCat.of (ComplexPoint Y.over)) ℚ).2.1⟩
  obtain ⟨a, ha⟩ := hu
  apply DirectSum.ext
  intro r
  by_cases hr : r = 0
  · rw [hc]
    exact DirectSum.of_eq_of_ne _ _ _ (by omega)
  · rw [hone, ha]
    exact DirectSum.of_eq_of_ne _ _ _ hr

end HodgeAtoms.FormalRuling

namespace HodgeAtoms.FormalRuling
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

/-- The weight of a nonzero homogeneous descendant word and the evenness
of its total insertion degree follow from the virtual dimension. -/
theorem ordinary_word_degree (Y : SmoothProjectiveComplexVariety)
    (N : ℕ) [SmoothOfRelativeDimension N Y.over.hom]
    {I : Type} (b : I → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ)
    (deg : I → ℕ) (hb : ∀ i, ∃ c, b i = DirectSum.of _ (deg i) c)
    (w : List (ℕ ×ₗ I)) (d : effectiveNumericalCurveClasses Y.structureMap)
    (hne : (descendantCorrelators Y w.length (fun i => (ofLex (w.get i)).1)).2 d
      (fun i => b (ofLex (w.get i)).2) ≠ 0) :
    novikov_ring.actualNovikovGrading Y.over N d =
      6 - 2 * (N : ℤ) - (w.map fun j => 2 - (deg (ofLex j).2 : ℤ) - 2 * ((ofLex j).1 : ℤ)).sum ∧
    Even (w.map fun j => (deg (ofLex j).2 : ℤ)).sum := by
  have hs : SmoothOfRelativeDimension N Y.structureMap := ‹SmoothOfRelativeDimension N Y.over.hom›
  have hp : IsProper (Y.over.left ↘ Spec (.of ℂ)) := (inferInstance : IsProper Y.over.hom)
  have hs' : SmoothOfRelativeDimension N (Y.over.left ↘ Spec (.of ℂ)) := hs
  choose a ha using hb
  simp only [ha] at hne
  have hd := not_not.mp (mt (descendantCorrelators_eq_zero_of_homogeneous_degree Y N w.length
    (fun i => (ofLex (w.get i)).1) d (fun i => deg (ofLex (w.get i)).2)
      (fun i => a (ofLex (w.get i)).2)) hne)
  rw [Nat.cast_sum] at hd
  have hsum (f : ℕ ×ₗ I → ℤ) : (w.map f).sum = ∑ i, f (w.get i) := by
    have h := congrArg (fun l => (l.map f).sum) (List.ofFn_get w)
    simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_apply] using h.symm
  constructor
  · rw [actualNovikovGrading_eq_two_mul_numericalTangentFirstChernDegree, hsum]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    linarith
  · rw [hsum, hd]
    exact even_two_mul _

/-- A fixed weight and a finite set of curve classes bound the possible last
letters of a homogeneous Novikov word modulo a period neighborhood. -/
theorem novikov_word_tail {H I : Type*} [AddCommMonoid H] [Finite I]
    {E : H →+ ℝ} (S : Subalgebra ℂ (TauCeti.NovikovSeries ℂ H E))
    (hE : ∀ C : ℝ, {d | E d < C}.Finite) (g : H → ℤ) (deg : I → ℕ)
    (z : ℤ) (v : ℕ ×ₗ I → S)
    (hv : ∀ j d, (v j).val.coeff d ≠ 0 →
      g d = z - (2 - (deg (ofLex j).2 : ℤ) - 2 * ((ofLex j).1 : ℤ))) :
    ∀ U ∈ nhds (0 : S), {j | v j ∉ U}.Finite := by
  intro U hU
  have hb := (TauCeti.NovikovSeries.hasBasis_nhds_zero (R := ℂ) (N := E)).comap
    (Subtype.val : S → _)
  rw [show nhds (0 : S) = Filter.comap (Subtype.val : S → _)
    (nhds (0 : TauCeti.NovikovSeries ℂ H E)) from nhds_subtype_eq_comap] at hU
  obtain ⟨C, _, hC⟩ := hb.mem_iff.mp hU
  let T (d : H) := {j | (v j).val.coeff d ≠ 0}
  have hf (d : H) : (T d).Finite := by
    refine Set.Finite.of_injOn (f := fun j => (ofLex j).2)
      (fun _ _ => Set.mem_univ _) ?_ Set.finite_univ
    intro j hj k hk he
    have h₁ := hv j d hj
    have h₂ := hv k d hk
    change (ofLex j).2 = (ofLex k).2 at he
    rw [he] at h₁
    exact ofLex.injective (Prod.ext (by omega) he)
  refine ((hE C).biUnion (t := T) fun d _ => hf d).subset ?_
  intro j hj
  by_contra h
  apply hj
  apply hC
  apply TauCeti.NovikovSeries.mem_periodFiltration.mpr
  intro d hd
  by_contra hn
  exact h (Set.mem_iUnion₂.mpr ⟨d, hd, hn⟩)

variable (Y : SmoothProjectiveComplexVariety) (N : ℕ) [SmoothOfRelativeDimension N Y.over.hom]
  (A : InvertibleSheaf Y.scheme) (hA : IsAmple Y.scheme A)
  {I : Type}
  (b : I → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ) (deg : I → ℕ)

local notation "L" => ℕ ×ₗ I

/-- Realize the signed ordinary descendant words in the finite-weight subalgebra,
including the unstable cutoff, parity, smallness and tail bounds. -/
theorem ordinary_words [Finite I] (hb : ∀ i, ∃ c, b i = DirectSum.of _ (deg i) c) :
    ∃ C : List L → ↥(novikovRing ℂ Y.over N A hA),
      (∀ w d, (C w).val.coeff d =
        ((if d = 0 ∧ w.length < 3 then 0 else
          (-1 : ℚ) ^ (w.map (fun j => (ofLex j).1)).sum *
            (descendantCorrelators Y w.length (fun i => (ofLex (w.get i)).1)).2 d
              (fun i => b (ofLex (w.get i)).2) : ℚ) : ℂ)) ∧
      (∀ w d, (C w).val.coeff d ≠ 0 → novikov_ring.actualNovikovGrading Y.over N d =
        6 - 2 * (N : ℤ) - (w.map fun j => 2 - (deg (ofLex j).2 : ℤ) - 2 * ((ofLex j).1 : ℤ)).sum) ∧
      (∀ w, Odd (w.map fun j => (deg (ofLex j).2 : ℤ)).sum → C w = 0) ∧
      (∀ w, w.length < 3 → IsTopologicallyNilpotent (C w)) ∧
      (∀ w, ∀ U ∈ nhds (0 : ↥(novikovRing ℂ Y.over N A hA)), {j | C (w ++ [j]) ∉ U}.Finite) := by
  let E := energyOnEffectiveNumericalClasses Y.structureMap A
  let g := novikov_ring.actualNovikovGrading Y.over N
  let W (w : List L) := 6 - 2 * (N : ℤ) -
    (w.map fun j => 2 - (deg (ofLex j).2 : ℤ) - 2 * ((ofLex j).1 : ℤ)).sum
  let F (w : List L) (d : effectiveNumericalCurveClasses Y.structureMap) : ℚ :=
    if d = 0 ∧ w.length < 3 then 0 else
      (-1 : ℚ) ^ (w.map (fun j => (ofLex j).1)).sum *
        (descendantCorrelators Y w.length (fun i => (ofLex (w.get i)).1)).2 d
          (fun i => b (ofLex (w.get i)).2)
  have hE := (ampleEnergy_nonneg_and_finite Y.structureMap A hA).2
  let series (w : List L) : TauCeti.NovikovSeries ℂ _ E :=
    { coeff := fun d => (F w d : ℂ)
      finite_lt := fun c => (hE c).subset (fun _ h => h.2) }
  have hdeg (w : List L) (d) (hd : (series w).coeff d ≠ 0) :
      g d = W w ∧ Even (w.map fun j => (deg (ofLex j).2 : ℤ)).sum := by
    apply ordinary_word_degree Y N b deg hb w d
    intro h
    apply hd
    change (F w d : ℂ) = 0
    simp only [F, h, mul_zero, ite_self, Rat.cast_zero]
  have hm (w : List L) : series w ∈ novikovRing ℂ Y.over N A hA := by
    rw [novikovRing_eq_finiteDegreeSubalgebra, ESeries.mem_finiteDegreeSubalgebra_iff]
    change (g '' (series w).support).Finite
    refine (Set.finite_singleton (W w)).subset ?_
    rintro _ ⟨d, hd, rfl⟩
    exact (hdeg w d (TauCeti.NovikovSeries.mem_support.mp hd)).1
  let C (w : List L) : ↥(novikovRing ℂ Y.over N A hA) := ⟨series w, hm w⟩
  refine ⟨C, fun w d => rfl, fun w d hd => (hdeg w d hd).1, ?_, ?_, ?_⟩
  · intro w hw
    apply Subtype.ext
    apply TauCeti.NovikovSeries.ext
    intro d
    change (series w).coeff d = (0 : TauCeti.NovikovSeries ℂ _ E).coeff d
    rw [TauCeti.NovikovSeries.coeff_zero]
    by_contra hd
    exact (Int.not_even_iff_odd.mpr hw) (hdeg w d hd).2
  · intro w hw
    apply novikov_nilpotent_of_coeff_zero _ (QRR.ampleEnergy_pos Y.structureMap A hA)
    change (F w 0 : ℂ) = 0
    simp [F, hw]
  · intro w
    refine novikov_word_tail _ hE g deg (W w) (fun j => C (w ++ [j])) ?_
    intro j d hd
    rw [(hdeg (w ++ [j]) d hd).1]
    simp [W, sub_sub, add_assoc]

/-- The bulk coefficient of the signed word series is the actual Novikov
potential, coefficient by coefficient. -/
theorem ordinary_words_bulk [LinearOrder I] [Module ℚ ↥(novikovRing ℂ Y.over N A hA)] (C : List L → ↥(novikovRing ℂ Y.over N A hA))
    (hC : ∀ w d, (C w).val.coeff d =
      ((if d = 0 ∧ w.length < 3 then 0 else
        (-1 : ℚ) ^ (w.map (fun j => (ofLex j).1)).sum *
          (descendantCorrelators Y w.length (fun i => (ofLex (w.get i)).1)).2 d
            (fun i => b (ofLex (w.get i)).2) : ℚ) : ℂ))
    (compat : ∀ (j : L) r, b (ofLex j).2 r ≠ 0 →
      decide (deg (ofLex j).2 % 2 = 1) = decide (r % 2 = 1))
    (m : L →₀ ℕ) :
    ordinaryNovikovDescendantPotential Y N A hA (fun j : L => b (ofLex j).2)
      (fun j => (ofLex j).1) (fun j => decide (deg (ofLex j).2 % 2 = 1)) compat m =
    descendantBulkCoefficient (fun j : L => decide (deg (ofLex j).2 % 2 = 1)) m C := by
  apply Subtype.ext
  apply TauCeti.NovikovSeries.ext
  intro d
  let ev : ↥(novikovRing ℂ Y.over N A hA) →+ ℂ :=
    { toFun := fun x => x.val.coeff d
      map_zero' := TauCeti.NovikovSeries.coeff_zero d
      map_add' := fun x y => TauCeti.NovikovSeries.coeff_add x.val y.val d }
  let cast : ℚ →ₗ[ℚ] ℂ := (Rat.castHom ℂ).toAddMonoidHom.toRatLinearMap
  rw [ordinaryNovikovDescendantPotential_coeff, ordinaryRationalDescendantPotentialCoefficient_eq]
  change cast (descendantBulkCoefficient _ m _) = ev.toRatLinearMap (descendantBulkCoefficient _ m C)
  rw [descendantBulkCoefficient_map]
  refine Eq.trans ?_ (descendantBulkCoefficient_map ev.toRatLinearMap
    (fun j : L => decide (deg (ofLex j).2 % 2 = 1)) m C).symm
  apply congrArg (descendantBulkCoefficient (fun j : L => decide (deg (ofLex j).2 % 2 = 1)) m)
  exact funext fun w => (hC w d).symm

open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse

/-- The finite-actual-weight Novikov algebra with its period topology satisfies
the coefficient hypotheses in the ruling, with the prescribed support grading. -/
theorem ordinary_admissible :
    let S := novikovRing ℂ Y.over N A hA
    let g := novikov_ring.actualNovikovGrading Y.over N
    ∃ s : SupercommutativeRing S,
      (∀ x : S, (g '' Function.support (fun d => x.val.coeff d)).Finite) ∧
      (∀ w (x : S), x ∈ s.grading w ↔ ∀ d, x.val.coeff d ≠ 0 → (g d, (0 : ZMod 2)) = w) ∧
      (letI := s.graded
       ∀ U ∈ nhds (0 : S), ∃ J : Ideal S, J.IsTwoSided ∧ J.IsHomogeneous s.grading ∧
         IsOpen (J : Set S) ∧ (J : Set S) ⊆ U) ∧
      (∀ w, IsComplete (s.grading w : Set S)) ∧
      (∀ c : ℂ, algebraMap ℂ S c ∈ s.grading (0, 0)) ∧
      (∀ w x, x ∈ s.grading (w, 1) → x * x = 0) := by
  intro S g
  obtain ⟨s, hm, h⟩ := novikov_admissible S g (ampleEnergy_nonneg_and_finite Y.structureMap A hA).1
    (by
      intro x
      dsimp only [S]
      rw [novikovRing_eq_finiteDegreeSubalgebra]
      exact ESeries.mem_finiteDegreeSubalgebra_iff _ _ _)
  exact ⟨s, novikovRing_finiteGradingImage ℂ Y.over N A hA, hm, h⟩

end HodgeAtoms.FormalRuling

namespace HodgeAtoms.FormalRuling
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

variable (Y : SmoothProjectiveComplexVariety)
local notation "V" => OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ

/-- In numerical degree zero, a positive power at any one of the three markings
annihilates the descendant correlator, regardless of the other powers. -/
theorem numerical_three_psi_zero (b : Fin 3 → ℕ) (i : Fin 3) (hi : b i ≠ 0)
    (x : Fin 3 → V) : (descendantCorrelators Y 3 b).2 0 x = 0 := by
  rw [descendantNumericalCorrelator_zero]
  by_cases hn : descendantCycleDim Y 3 b 0 < 0
  · exact descendantCorrelators_one_apply_neg Y 3 b 0 x hn
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ descendantCycleDim Y 3 b 0 by omega)
  rw [descendantCorrelator_eq_pairing Y 3 b 0 x d hd]
  suffices h : descendantPsiCapClass Y 3 0 b (d : ℤ) = 0 by
    rw [h]
    exact (descendantPairing_sum_zero Y 3 0 d x).1
  let M := Stack.stableMapDMRealization Y 3 0
  let VFC := ∀ m : ℤ, Stack.rationalChowGroup M.X m
  have hstep (j : Fin 3) (a : VFC) : stableMapPsiPowerStep Y 3 0 j a = 0 := by
    funext m
    rw [stableMapPsiPowerStep_apply]
    rw [← firstChernChowOperation_stableMapPsiPowerCotangentModule Y 3 0
      (Stack.stableMapDMRealization_properties.{0} Y 3 0).2.2.2.1
      (Stack.chosenStableMapMarkedCotangentPresentation Y 3 0
        (Stack.stableMapDMRealization_properties.{0} Y 3 0).2.2.2.1)
      j (m + 1) (a (m + 1)), degreeZero_threePoint_firstChern_eq_zero]
    have hc {u v : ℤ} (e : u = v) :
        cast (congrArg (fun k => Stack.rationalChowGroup M.X k) e)
          (0 : Stack.rationalChowGroup M.X u) = 0 := by cases e; rfl
    exact hc (u := m + 1 - ((1 : ℕ) : ℤ)) (v := m) (by omega)
  let L := (List.finRange 3).flatMap (fun j => List.replicate (b j) j)
  have hmem : i ∈ L :=
    List.mem_flatMap_of_mem (List.mem_finRange i) (List.mem_replicate.mpr ⟨hi, rfl⟩)
  obtain ⟨j, l, hl⟩ := List.exists_cons_of_ne_nil (show L ≠ [] by
    intro he
    rw [he] at hmem
    cases hmem)
  let step (a : VFC) (k : Fin 3) := stableMapPsiPowerStep Y 3 0 k a
  have hz (l' : List (Fin 3)) : l'.foldl step 0 = 0 := by
    induction l' with
    | nil => rfl
    | cons k t ih =>
      rw [List.foldl_cons, show step 0 k = 0 from hstep k 0, ih]
  rw [descendantPsiCapClass_eq_fold]
  let a : VFC := fun m => Stack.virtualFundamentalClass Y 3 0 m
  change L.foldl step a (d : ℤ) = 0
  rw [hl, List.foldl_cons, show step a j = 0 from hstep j a, hz]
  rfl

/-- String and dilaton equations after summation over the finite fiber of a
stable numerical class. -/
theorem numerical_unit_equations (A : InvertibleSheaf Y.scheme) (hA : IsAmple Y.scheme A)
    (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap) (h : d ≠ 0 ∨ 3 ≤ n)
    (b : Fin n → ℕ) (x : Fin n → V) :
    ((descendantCorrelators Y (n + 1) (Fin.cons 0 b)).2 d (Fin.cons 1 x) =
      ∑ i : Fin n, if b i = 0 then 0 else
        (descendantCorrelators Y n (Function.update b i (b i - 1))).2 d x) ∧
    (descendantCorrelators Y (n + 1) (Fin.cons 1 b)).2 d (Fin.cons 1 x) =
      ((n : ℚ) - 2) * (descendantCorrelators Y n b).2 d x := by
  classical
  let _ := ComplexPoint.secondCountableTopology Y.over
  let s := (representedStableMapHomologyClasses_finite Y d).toFinset
  have hs : ∀ β ∈ s, β ≠ 0 ∨ 3 ≤ n := by
    intro β hβ
    exact h.imp (fun hd => representedStableMapHomologyClasses_ne_zero Y A hA d hd β
      ((Set.Finite.mem_toFinset _).mp hβ)) id
  constructor
  · rw [descendantNumericalCorrelator_eq_sum]
    calc
      _ = ∑ β ∈ s, ∑ i : Fin n, if b i = 0 then 0 else
          (descendantCorrelators Y n (Function.update b i (b i - 1))).1 β x :=
        Finset.sum_congr rfl fun β hβ => (descendantString Y n β (hs β hβ) b x).1
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_ite_irrel, Finset.sum_const_zero, descendantNumericalCorrelator_eq_sum]
  · rw [descendantNumericalCorrelator_eq_sum, descendantNumericalCorrelator_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β hβ => descendantDilaton Y n β (hs β hβ) b x

end HodgeAtoms.FormalRuling

namespace HodgeAtoms.FormalRuling
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

variable {Y : SmoothProjectiveComplexVariety} {I : Type}
local notation "L" => ℕ ×ₗ I
local notation "V" => OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ
variable {b : I → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ} {d : effectiveNumericalCurveClasses Y.structureMap}
  {C : List (ℕ ×ₗ I) → ℚ}
  (hC : ∀ w, C w = if d = 0 ∧ w.length < 3 then 0 else
    (-1 : ℚ) ^ (w.map (fun j => (ofLex j).1)).sum *
      (descendantCorrelators Y w.length (fun i => (ofLex (w.get i)).1)).2 d
        (fun i => b (ofLex (w.get i)).2))

include hC

/-- Read a signed word on a stable tuple with the original finite indexing. -/
theorem signed_word_tuple {n : ℕ} (v : Fin n → L) (h : d ≠ 0 ∨ 3 ≤ n) :
    C (List.ofFn v) = (-1 : ℚ) ^ (∑ i, (ofLex (v i)).1) *
      (descendantCorrelators Y n (fun i => (ofLex (v i)).1)).2 d
        (fun i => b (ofLex (v i)).2) := by
  generalize he : List.ofFn v = w
  have hn : w.length = n := by rw [← he, List.length_ofFn]
  subst n
  have hv : v = w.get := List.ofFn_injective (he.trans (List.ofFn_get w).symm)
  subst v
  rw [hC, ite_eq_right (fun he => h.elim (fun hn => hn he.1) (fun hn => hn.not_gt he.2))]
  have hs := congrArg (fun l : List L => (l.map (fun j => (ofLex j).1)).sum) (List.ofFn_get w)
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply] at hs
  rw [hs]

/-- Lowering a nonzero power negates the common sign of a stable word. -/
theorem signed_word_lower (w : List L) (h : d ≠ 0 ∨ 3 ≤ w.length) (i : Fin w.length)
    (hi : (ofLex (w.get i)).1 ≠ 0) :
    C (w.set i (lower (w.get i))) =
      -((-1 : ℚ) ^ (∑ j, (ofLex (w.get j)).1) *
        (descendantCorrelators Y w.length
          (Function.update (fun j => (ofLex (w.get j)).1) i ((ofLex (w.get i)).1 - 1))).2 d
          (fun j => b (ofLex (w.get j)).2)) := by
  let p := fun j => (ofLex (w.get j)).1
  let v := Function.update w.get i (lower (w.get i))
  have he : List.ofFn v = w.set i (lower (w.get i)) := by
    unfold v
    rw [List.ofFn_update, List.ofFn_get, List.set_eq_take_cons_drop _ i.isLt]
  have hp : (fun j => (ofLex (v j)).1) = Function.update p i (p i - 1) := by
    funext j
    by_cases hj : j = i <;> simp [v, p, hj, ofLex_lower]
  have hb : (fun j => b (ofLex (v j)).2) = fun j => b (ofLex (w.get j)).2 := by
    funext j
    by_cases hj : j = i <;> simp [v, hj, ofLex_lower]
  have hs : (∑ j, p j) = (∑ j, (ofLex (v j)).1) + 1 := by
    change (∑ j, p j) = (∑ j, (fun t => (ofLex (v t)).1) j) + 1
    rw [hp, Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase,
      ← Finset.add_sum_erase Finset.univ p (Finset.mem_univ i)]
    change p i ≠ 0 at hi
    omega
  rw [← he, signed_word_tuple hC v h, hb]
  change _ = -((-1 : ℚ) ^ (∑ j, p j) * _)
  rw [hs, pow_succ]
  rw [hp]
  ring

variable {one : I} (hone : b one = 1)
include hone

/-- The stable signed string and dilaton identities at a numerical class. -/
theorem signed_word_stable_unit (A : InvertibleSheaf Y.scheme) (hA : IsAmple Y.scheme A)
    (w : List L) (h : d ≠ 0 ∨ 3 ≤ w.length) :
    (C (toLex (0, one) :: w) =
      -(∑ i : Fin w.length, if (ofLex (w.get i)).1 = 0 then 0 else
        C (w.set i (lower (w.get i))))) ∧
    C (toLex (1, one) :: w) = (2 - (w.length : ℚ)) * C w := by
  let p := fun i => (ofLex (w.get i)).1
  let x := fun i => b (ofLex (w.get i)).2
  have hc (k : ℕ) : C (toLex (k, one) :: w) =
      (-1 : ℚ) ^ (k + ∑ i, p i) *
        (descendantCorrelators Y (w.length + 1) (Fin.cons k p)).2 d (Fin.cons 1 x) := by
    let v : Fin (w.length + 1) → L := Fin.cons (toLex (k, one)) w.get
    have he : List.ofFn v = toLex (k, one) :: w := by unfold v; rw [List.ofFn_cons, List.ofFn_get]
    have hp : (fun i => (ofLex (v i)).1) = Fin.cons k p := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    have hx : (fun i => b (ofLex (v i)).2) = Fin.cons 1 x := by
      funext i
      exact Fin.cases hone (fun _ => rfl) i
    rw [← he, signed_word_tuple hC v (h.imp_right (fun _ => by omega)), hx, hp]
    rw [Fin.sum_univ_succ]
    rfl
  obtain ⟨hs, hd⟩ := numerical_unit_equations Y A hA w.length d h p x
  constructor
  · rw [hc, zero_add, hs, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : (ofLex (w.get i)).1 = 0
    · rw [ite_eq_left (show p i = 0 from hi), ite_eq_left hi, mul_zero, neg_zero]
    · rw [ite_eq_right (show p i ≠ 0 from hi), ite_eq_right hi, signed_word_lower hC w h i hi, neg_neg]
  · have hw := signed_word_tuple hC w.get h
    rw [List.ofFn_get] at hw
    rw [hc, hd, hw, add_comm 1, pow_succ]
    dsimp only [x, p]
    ring

/-- The boundary triple with a unit has no descendants. Its primary term
is the pairing with the unit moved to the last slot. -/
theorem signed_word_boundary (deg : I → ℕ)
    (hb : ∀ i, ∃ c, b i = DirectSum.of _ (deg i) c) (hd : d = 0)
    (k : ℕ) (x y : L) :
    C [toLex (k, one), x, y] =
      if k = 0 ∧ (ofLex x).1 = 0 ∧ (ofLex y).1 = 0 then
        (descendantCorrelators Y 3 (fun _ => 0)).2 0 ![b (ofLex x).2, b (ofLex y).2, 1]
      else 0 := by
  subst d
  let p : Fin 3 → ℕ := ![k, (ofLex x).1, (ofLex y).1]
  let a : Fin 3 → V := ![1, b (ofLex x).2, b (ofLex y).2]
  have hv : List.ofFn (![toLex (k,one), x, y] : Fin 3 → L) = [toLex (k,one), x, y] := by
    simp [List.ofFn_succ]
  have hp : (fun i => (ofLex ((![toLex (k,one), x, y] : Fin 3 → L) i)).1) = p := by
    funext i; fin_cases i <;> rfl
  have ha : (fun i => b (ofLex ((![toLex (k,one), x, y] : Fin 3 → L) i)).2) = a := by
    funext i; fin_cases i
    · exact hone
    · rfl
    · rfl
  rw [← hv, signed_word_tuple hC _ (Or.inr le_rfl), hp, ha]
  split
  · next h =>
    have hz : p = fun _ => 0 := by
      funext i
      fin_cases i
      · exact h.1
      · exact h.2.1
      · exact h.2.2
    rw [hz, Finset.sum_const_zero, pow_zero, one_mul]
    exact (primary_unit_rotation Y _ _ _ _ (hb (ofLex x).2) (hb (ofLex y).2)).1.symm
  · next h =>
    have hn : ∃ i, p i ≠ 0 := by
      by_contra! he
      exact h ⟨he 0, he 1, he 2⟩
    obtain ⟨i, hi⟩ := hn
    rw [numerical_three_psi_zero Y p i hi a, mul_zero]

/-- The two signed unit relations including the unstable correction at
numerical degree zero. -/
theorem signed_word_unit (A : InvertibleSheaf Y.scheme) (hA : IsAmple Y.scheme A)
    (deg : I → ℕ) (hb : ∀ i, ∃ c, b i = DirectSum.of _ (deg i) c) (w : List L) :
    (C (toLex (0, one) :: w) =
      -(∑ i : Fin w.length, if (ofLex (w.get i)).1 = 0 then 0 else
        C (w.set i (lower (w.get i)))) +
      (match w with
        | [x,y] => if d = 0 ∧ (ofLex x).1 = 0 ∧ (ofLex y).1 = 0 then
            (descendantCorrelators Y 3 (fun _ => 0)).2 0 ![b (ofLex x).2, b (ofLex y).2, 1]
          else 0
        | _ => 0)) ∧
    C (toLex (1, one) :: w) = (2 - (w.length : ℚ)) * C w := by
  by_cases h : d ≠ 0 ∨ 3 ≤ w.length
  · obtain ⟨hs, hd⟩ := signed_word_stable_unit hC hone A hA w h
    refine ⟨?_, hd⟩
    rw [hs]
    match w with
    | [] => exact (add_zero _).symm
    | [_] => exact (add_zero _).symm
    | [x,y] =>
      have hn : d ≠ 0 := h.resolve_right (by simp)
      simp [hn]
    | _ :: _ :: _ :: _ => exact (add_zero _).symm
  push Not at h
  have hz (v : List L) (hv : v.length < 3) : C v = 0 := by
    rw [hC, ite_eq_left ⟨h.1, hv⟩]
  have hs : (∑ i : Fin w.length, if (ofLex (w.get i)).1 = 0 then 0 else
      C (w.set i (lower (w.get i)))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hz (w.set i (lower (w.get i))) (by rw [List.length_set]; exact h.2), ite_self]
  rw [hz w h.2, mul_zero, hs, neg_zero, zero_add]
  match w with
  | [] => exact ⟨hz _ (by simp), hz _ (by simp)⟩
  | [_] => exact ⟨hz _ (by simp), hz _ (by simp)⟩
  | [x,y] =>
    rw [signed_word_boundary hC hone deg hb h.1, signed_word_boundary hC hone deg hb h.1]
    simp [h.1]
  | _ :: _ :: _ :: _ => simp at h; omega

end HodgeAtoms.FormalRuling

namespace HodgeAtoms.FormalRuling
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

variable (Y : SmoothProjectiveComplexVariety) (N : ℕ) [SmoothOfRelativeDimension N Y.over.hom]
  (A : InvertibleSheaf Y.scheme) (hA : IsAmple Y.scheme A)
  {I : Type} [LinearOrder I]
  (b : I → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ) (deg : I → ℕ)

local notation "L" => ℕ ×ₗ I

/-- The signed Novikov word series satisfies both unit relations. The primary
pairing is inserted by the algebra map and is supported at class zero. -/
theorem novikov_word_unit (C : List L → ↥(novikovRing ℂ Y.over N A hA))
    (hC : ∀ w d, (C w).val.coeff d =
      ((if d = 0 ∧ w.length < 3 then 0 else
        (-1 : ℚ) ^ (w.map (fun j => (ofLex j).1)).sum *
          (descendantCorrelators Y w.length (fun i => (ofLex (w.get i)).1)).2 d
            (fun i => b (ofLex (w.get i)).2) : ℚ) : ℂ))
    (hb : ∀ i, ∃ c, b i = DirectSum.of _ (deg i) c) (one : I) (hone : b one = 1)
    (w : List L) :
    (C (toLex (0, one) :: w) =
      -(∑ i : Fin w.length, if (ofLex (w.get i)).1 = 0 then 0 else
        C (w.set i (lower (w.get i)))) +
      (match w with
        | [x,y] => if (ofLex x).1 = 0 ∧ (ofLex y).1 = 0 then
            algebraMap ℂ ↥(novikovRing ℂ Y.over N A hA) ((descendantCorrelators Y 3 (fun _ => 0)).2 0
              ![b (ofLex x).2, b (ofLex y).2, 1] : ℂ)
          else 0
        | _ => 0)) ∧
    C (toLex (1, one) :: w) = (2 - (w.length : ℤ)) • C w := by
  let ev (d : effectiveNumericalCurveClasses Y.structureMap) : ↥(novikovRing ℂ Y.over N A hA) →+ ℂ :=
    { toFun := fun x => x.val.coeff d
      map_zero' := TauCeti.NovikovSeries.coeff_zero d
      map_add' := fun x y => TauCeti.NovikovSeries.coeff_add x.val y.val d }
  let F (d : effectiveNumericalCurveClasses Y.structureMap) (v : List L) : ℚ :=
    if d = 0 ∧ v.length < 3 then 0 else
      (-1 : ℚ) ^ (v.map (fun j => (ofLex j).1)).sum *
        (descendantCorrelators Y v.length (fun i => (ofLex (v.get i)).1)).2 d
          (fun i => b (ofLex (v.get i)).2)
  have he (d) (v) : ev d (C v) = (F d v : ℂ) := hC v d
  have hu (d) := signed_word_unit (C := F d) (d := d) (b := b) (fun _ => rfl) hone A hA deg hb w
  have ext (x y : ↥(novikovRing ℂ Y.over N A hA)) (h : ∀ d, ev d x = ev d y) : x = y :=
    Subtype.ext (TauCeti.NovikovSeries.ext h)
  constructor
  · apply ext
    intro d
    have hc (c : ℂ) : ev d (algebraMap ℂ ↥(novikovRing ℂ Y.over N A hA) c) = if d = 0 then c else 0 := by
      change (algebraMap ℂ (TauCeti.NovikovSeries ℂ _
        (energyOnEffectiveNumericalClasses Y.structureMap A)) c).coeff d = _
      rw [TauCeti.NovikovSeries.algebraMap_self_apply, TauCeti.NovikovSeries.coeff_single,
        Pi.single_apply]
    have corr (p : Prop) [Decidable p] (c : ℚ) :
        ((if d = 0 ∧ p then c else 0 : ℚ) : ℂ) =
          ev d (if p then algebraMap ℂ ↥(novikovRing ℂ Y.over N A hA) (c : ℂ) else 0) := by
      by_cases hp : p
      · rw [ite_eq_left hp, hc]
        by_cases hd : d = 0
        · rw [ite_eq_left ⟨hd, hp⟩, ite_eq_left hd]
        · rw [ite_eq_right (fun h => hd h.1), ite_eq_right hd, Rat.cast_zero]
      · rw [ite_eq_right (fun h => hp h.2), ite_eq_right hp, Rat.cast_zero, map_zero]
    rw [he, (hu d).1, Rat.cast_add, Rat.cast_neg, Rat.cast_sum, map_add]
    erw [map_neg (ev d), map_sum (ev d)]
    congr 1
    · simp only [apply_ite (ev d), map_zero, he, apply_ite (fun x : ℚ => (x : ℂ)), Rat.cast_zero]
    · match w with
      | [] => exact Rat.cast_zero.trans (map_zero (ev d)).symm
      | [_] => exact Rat.cast_zero.trans (map_zero (ev d)).symm
      | [x,y] =>
        exact corr ((ofLex x).1 = 0 ∧ (ofLex y).1 = 0)
          ((descendantCorrelators Y 3 (fun _ => 0)).2 0 ![b (ofLex x).2, b (ofLex y).2, 1])
      | _ :: _ :: _ :: _ => exact Rat.cast_zero.trans (map_zero (ev d)).symm
  · apply ext
    intro d
    rw [he, (hu d).2]
    erw [map_zsmul (ev d)]
    rw [he, zsmul_eq_mul]
    push_cast <;> rfl

end HodgeAtoms.FormalRuling
