module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stable_map_relabeling_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.numerical_swap
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.arity
import Mathlib.Data.List.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms
open Stack

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

open scoped Classical in
/-- The signed word evaluation in the rational potential is graded symmetric
when adjacent relabellings lift to the chosen marked curves. -/
theorem rationalPotentialWord_swap_of_curve_equiv
    (Y : SmoothProjectiveComplexVariety)
    (D : effectiveNumericalCurveClasses Y.structureMap)
    {J : Type*} (ins : J → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ)
    (deg power : J → ℕ) (hom : ∀ j, ∃ c, ins j = DirectSum.of _ (deg j) c)
    (lift : ∀ (n : ℕ) (a b : Fin n), b.val = a.val + 1 →
      ∀ β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over),
      let M := (stableMapDMRealization Y n β).X
      let p := chosenStableMapMarkedCotangentPresentation Y n β (stableMapDMRealization_dm Y n β).1
      let r := stableMapRelabelingMorphism Y n β (Equiv.swap a b)
      ∃ φ : StackInGroupoids.Hom p.U p.U, φ.IsFiberwiseEquiv ∧
        Nonempty (Cell(p.U, M; φ.vcomp p.π, p.π.vcomp r.left)) ∧
        ∀ i : Fin n, Nonempty (Cell(M, p.U; (p.σ (Equiv.swap a b i)).vcomp φ,
          Pseudofunctor.StrongTrans.vcomp r.left (p.σ i))))
    (l : List J) (x y : J) (r : List J) :
    let C (w : List J) := if D = 0 ∧ w.length < 3 then (0 : ℚ) else
      (-1 : ℚ) ^ (w.map power).sum *
        (descendantCorrelators Y w.length (fun i => power (w.get i))).2 D
          (fun i => ins (w.get i))
    C (l ++ x :: y :: r) =
      ((-1 : ℚ) ^ (if decide (deg x % 2 = 1) = true ∧ decide (deg y % 2 = 1) = true
        then 1 else 0)) • C (l ++ y :: x :: r) := by
  classical
  intro C
  have get_adjacent_swap (l₁ : List J) (x y : J) (l₂ : List J)
      (i : Fin (l₁ ++ x :: y :: l₂).length) :
      (l₁ ++ y :: x :: l₂).get
          ⟨i.val, by
            have h := i.isLt
            simp only [List.length_append, List.length_cons] at h ⊢
            omega⟩ =
        (l₁ ++ x :: y :: l₂).get
          (Equiv.swap ⟨l₁.length, by simp⟩ ⟨l₁.length + 1, by simp⟩ i) := by
    have hQ : (l₁ ++ y :: x :: l₂)[i.val]? =
        (l₁ ++ x :: y :: l₂)[(Equiv.swap ⟨l₁.length, by simp⟩
          ⟨l₁.length + 1, by simp⟩ i).val]? := by
      rcases Nat.lt_trichotomy i.val l₁.length with hlt | heq | hgt
      · have hi1 : i ≠ ⟨l₁.length, by simp⟩ := by
          intro h; have hv := congrArg Fin.val h; simp at hv; omega
        have hi2 : i ≠ ⟨l₁.length + 1, by simp⟩ := by
          intro h; have hv := congrArg Fin.val h; simp at hv; omega
        rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2,
          List.getElem?_append_left hlt, List.getElem?_append_left hlt]
      · have hi : i = ⟨l₁.length, by simp⟩ := Fin.ext heq
        subst hi
        rw [Equiv.swap_apply_left,
          List.getElem?_append_right (Nat.le_refl l₁.length),
          List.getElem?_append_right (Nat.le_add_right l₁.length 1)]
        simp
      · by_cases heq2 : i.val = l₁.length + 1
        · have hi : i = ⟨l₁.length + 1, by simp⟩ := Fin.ext heq2
          subst hi
          rw [Equiv.swap_apply_right,
            List.getElem?_append_right (Nat.le_add_right l₁.length 1),
            List.getElem?_append_right (Nat.le_refl l₁.length)]
          simp
        · have hi1 : i ≠ ⟨l₁.length, by simp⟩ := by
            intro h; have hv := congrArg Fin.val h; simp at hv; omega
          have hi2' : i ≠ ⟨l₁.length + 1, by simp⟩ := by
            intro h; have hv := congrArg Fin.val h; simp at hv; omega
          rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2',
            List.getElem?_append_right (Nat.le_of_lt hgt),
            List.getElem?_append_right (Nat.le_of_lt hgt)]
          obtain ⟨k, hk⟩ : ∃ k, i.val - l₁.length = k + 2 := ⟨i.val - l₁.length - 2, by omega⟩
          rw [hk, List.getElem?_cons_succ, List.getElem?_cons_succ,
            List.getElem?_cons_succ, List.getElem?_cons_succ]
    rw [List.get_eq_getElem?, List.get_eq_getElem?]
    simp only [Fin.getElem?_fin]
    simp only [hQ]

  choose v hv using hom
  let w := l ++ y :: x :: r
  let u := l ++ x :: y :: r
  let a : Fin w.length := ⟨l.length, by simp [w]⟩
  let b : Fin w.length := ⟨l.length + 1, by simp [w]⟩
  let σ := Equiv.swap a b
  have perm : u.Perm w := List.Perm.append_left l (List.Perm.swap y x r)
  have hw : w.get a = y := by
    simp [w, a, List.getElem_append_right]
  have hb : w.get b = x := by
    simp [w, b, List.getElem_append_right]
  have hswap := descendantCorrelators_two_adjacent_swap_powers_of_curve_equiv Y w.length
    a b rfl (fun i => deg (w.get i)) (fun i => v (w.get i)) D
    (fun i => power (w.get i)) (lift _ a b rfl)
  have hg (i : Fin w.length) :
      u.get ⟨i.val, by rw [perm.length_eq]; exact i.isLt⟩ = w.get (σ i) :=
    get_adjacent_swap l y x r i
  have hc := descendantCorrelators_snd_cast D perm.length_eq.symm
    ((fun i => power (w.get i)) ∘ σ) (fun i => power (u.get i))
    (fun i => congrArg power (hg i).symm)
    (fun i => DirectSum.of _ (deg (w.get (σ i))) (v (w.get (σ i))))
    (fun i => ins (u.get i)) (fun i => by rw [hg]; exact (hv _).symm)
  have he : (fun i => DirectSum.of _ (deg (w.get i)) (v (w.get i))) =
      (fun i => ins (w.get i)) := funext fun i => (hv _).symm
  rw [he, hw, hb] at hswap
  change C u = _ • C w
  dsimp only [C]
  rw [← hc, hswap, (perm.map power).sum_eq]
  by_cases hu : D = 0 ∧ u.length < 3
  · have hw' : D = 0 ∧ w.length < 3 := by rwa [← perm.length_eq]
    rw [ite_eq_left hu, ite_eq_left hw', smul_zero]
  · have hw' : ¬ (D = 0 ∧ w.length < 3) := by rwa [← perm.length_eq]
    rw [ite_eq_right hu, ite_eq_right hw']
    by_cases hx : deg x % 2 = 1 <;> by_cases hy : deg y % 2 = 1 <;>
      simp [Int.odd_natCast, Nat.odd_iff, hx, hy, smul_eq_mul]

end HodgeAtoms
