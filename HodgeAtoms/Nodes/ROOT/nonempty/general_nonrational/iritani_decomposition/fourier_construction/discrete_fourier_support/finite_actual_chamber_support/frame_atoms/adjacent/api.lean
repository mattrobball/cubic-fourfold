module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.frame_atoms
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.frame_atoms
public import HodgeAtoms.Nodes.«def».iritani.borel_marking_symmetry.value_perm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.correlator_slot
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.stage_transfer_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.koszul_swap

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open HodgeAtoms.Stack HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

variable {Z : Type} [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]

/-- A pure Borel class is recovered from its specified component, including when zero. -/
theorem PureDegree.eq_component {r : ℕ} {x : BorelCohomologyRing Z ℂ} (h : PureDegree r x) :
    x = DirectSum.of (fun q => ↥(borelCohomology (ModuleCat.of ℂ ℂ) Z q)) r (x r) := by
  apply DirectSum.ext
  intro q
  by_cases e : q = r
  · subst q
    simp
  · rw [h q e]
    exact (DirectSum.of_eq_of_ne (β := fun n => ↥(borelCohomology (ModuleCat.of ℂ ℂ) Z n)) r q (x r) e).symm

/-- Extend a property of lists of homogeneous insertions by additivity in each slot. -/
theorem borelList_induction_pure
    (P : List (BorelCohomologyRing Z ℂ) → Prop)
    (hp : ∀ l, (∀ x ∈ l, ∃ r, PureDegree r x) → P l)
    (ha : ∀ u v x y, P (u ++ x :: v) → P (u ++ y :: v) → P (u ++ (x+y) :: v))
    (l : List (BorelCohomologyRing Z ℂ)) : P l := by
  induction l generalizing P with
  | nil => exact hp [] (by simp)
  | cons x l ih =>
    apply ih (fun t => P (x :: t))
    · intro t ht
      induction x using DirectSum.induction_on with
      | zero =>
        apply hp
        simp only [List.mem_cons]
        rintro a (rfl | h)
        · exact ⟨0, fun _ _ => rfl⟩
        · exact ht a h
      | of i a =>
        apply hp
        simp only [List.mem_cons]
        rintro b (rfl | h)
        · exact ⟨i, pureDegree_of_eq_of rfl⟩
        · exact ht b h
      | add a b h₁ h₂ => exact ha [] t a b h₁ h₂
    · intro u v a b
      exact ha (x :: u) v a b

/-- Indexing the list with two adjacent entries exchanged is precomposition by
the transposition of their positions. -/
theorem get_adjacent_transposition {α : Type*} (u v : List α) (x y z : α)
    (i j : Fin ((u ++ y :: x :: v) ++ [z]).length) (hi : i.val = u.length)
    (hj : j.val = u.length + 1)
    (e : ((u ++ x :: y :: v) ++ [z]).length = ((u ++ y :: x :: v) ++ [z]).length) :
    (fun t => ((u ++ x :: y :: v) ++ [z]).get (Fin.cast e.symm t)) =
      fun t => ((u ++ y :: x :: v) ++ [z]).get (Equiv.swap i j t) := by
  funext t
  by_cases h : t = i
  · subst t
    simp only [Equiv.swap_apply_left, List.get_eq_getElem,
      Fin.val_cast, hi, hj]
    have h₁ : u.length < (u ++ x :: y :: v).length := by simp
    have h₂ : u.length + 1 < (u ++ y :: x :: v).length := by simp
    rw [List.getElem_append_left h₁, List.getElem_append_left h₂]
    simp [List.getElem_append_right]
  by_cases h' : t = j
  · subst t
    simp only [Equiv.swap_apply_right, List.get_eq_getElem,
      Fin.val_cast, hi, hj]
    have h₁ : u.length + 1 < (u ++ x :: y :: v).length := by simp
    have h₂ : u.length < (u ++ y :: x :: v).length := by simp
    rw [List.getElem_append_left h₁, List.getElem_append_left h₂]
    simp [List.getElem_append_right]
  rw [Equiv.swap_apply_of_ne_of_ne h h']
  simp only [List.get_eq_getElem, Fin.val_cast]
  by_cases hl : t.val < (u ++ x :: y :: v).length
  case neg =>
    have hl' : (u ++ y :: x :: v).length ≤ t.val := by simpa using Nat.le_of_not_gt hl
    rw [List.getElem_append_right (Nat.le_of_not_gt hl), List.getElem_append_right hl']
    simp
  have hl' : t.val < (u ++ y :: x :: v).length := by simpa using hl
  rw [List.getElem_append_left hl, List.getElem_append_left hl']
  by_cases ht : t.val < u.length
  · rw [List.getElem_append_left ht, List.getElem_append_left ht]
  have hn : u.length ≤ t.val := by omega
  rw [List.getElem_append_right hn, List.getElem_append_right hn]
  have tail : ∀ k : ℕ, 2 ≤ k → ∀ (h₁ : k < (x :: y :: v).length)
      (h₂ : k < (y :: x :: v).length), (x :: y :: v)[k]'h₁ = (y :: x :: v)[k]'h₂ := by
    rintro (_ | (_ | k)) hk h₁ h₂
    · omega
    · omega
    · rfl
  apply tail
  omega

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
attribute [local instance] Classical.propDecidable

/-- Stagewise permutation of the evaluation cycles gives the adjacent Koszul rule
for correlator covectors, with unrestricted insertions outside the exchanged pair. -/
theorem correlator_adjacent_of_stage_perm
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (hstage_perm : ∀ (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap)
      (i j : Fin n), j.val = i.val + 1 →
      let σ := Equiv.swap i j
      ∀
      (stages : ∀ s, FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d) n s (2 * s)
        (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s))
      (_mark : ∀ s (x : representedStableMapNumericalFiber Y d),
        IsGeometricStableMapBorelStage Y n x.val.2 s ((stages s).reindex (fun _ : PUnit.{1} => x)))
      (s : ℕ) (x : representedStableMapNumericalFiber Y d),
      ∃ c : (stages s).P ⟶ (stages s).P,
        complexAnalytification.map c ≫ (stages s).p = (stages s).p ∧
        (∀ t : Fin n, complexAnalytification.map c ≫ (stages s).pr t =
          (stages s).pr (σ t)) ∧
        ∀ (b : Fin n → ℕ) (t : ℕ)
          (hAdeg : (stageCappedCycle (stages s) x b).1 = (t : ℤ))
          (hSdeg : (stageCappedCycle (stages s) x (b ∘ σ)).1 = (t : ℤ)),
          homologyMap ℚ (2 * t) (complexAnalytification.map c)
            (stageEvaluationCycle (stages s) x b t hAdeg) =
          stageEvaluationCycle (stages s) x (b ∘ σ) t hSdeg) :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    let A := Polynomial ℂ
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (B : H ≃ₗ[A] Module.Dual A H)
      (C : effectiveNumericalCurveClasses Y.structureMap → ℕ → List H → Module.Dual A H),
      GeometricBorelFundamentalSolutionInputs Y B C →
      ∀ d k (pre post : List H) (x y : H) (p q : ℕ),
        PureDegree p x → PureDegree q y →
        C d k (pre ++ x :: y :: post) =
          ((-1 : A) ^ (p * q)) • C d k (pre ++ y :: x :: post) := by
  classical
  intro H A
  let : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro B C hin d k pre post x y p q hx hy
  have add := correlator_slot_add_at Y C hin.2 borelLambda_aeval_punit_injective d k
  revert pre
  refine borelList_induction_pure (Z := ComplexPoint Y.over) (fun u =>
    C d k (u ++ x :: y :: post) = ((-1 : A) ^ (p * q)) • C d k (u ++ y :: x :: post)) ?_ ?_
  · intro pre hpre
    revert post
    refine borelList_induction_pure (Z := ComplexPoint Y.over) (fun v =>
      C d k (pre ++ x :: y :: v) = ((-1 : A) ^ (p * q)) • C d k (pre ++ y :: x :: v)) ?_ ?_
    · intro post hpost
      apply LinearMap.ext
      intro b
      suffices pure : ∀ b : H, (∃ r, PureDegree r b) →
          C d k (pre ++ x :: y :: post) b =
            ((-1 : A) ^ (p*q)) * C d k (pre ++ y :: x :: post) b by
        rw [LinearMap.smul_apply, smul_eq_mul]
        induction b using DirectSum.induction_on with
        | zero => rw [map_zero, map_zero, mul_zero]
        | of i z => exact pure _ ⟨i, pureDegree_of_eq_of rfl⟩
        | add a b ha hb => rw [map_add, map_add, mul_add, ha, hb]
      clear b
      intro b hb
      let l := pre ++ y :: x :: post
      let l' := pre ++ x :: y :: post
      let L := l ++ [b]
      let L' := l' ++ [b]
      have el : l'.length = l.length := by simp [l, l']
      have e : L'.length = L.length := by simp [L, L', el]
      let i : Fin L.length := ⟨pre.length, by simp [L,l]⟩
      let j : Fin L.length := ⟨pre.length+1, by simp [L,l]⟩
      let σ := Equiv.swap i j
      let ψ : Fin L.length → ℕ := fun t => if t.val = l.length then k else 0
      have hψ : ∀ t, ψ (σ t) = ψ t := by
        intro t
        have hi : i.val ≠ l.length := by simp [i,l]
        have hj : j.val ≠ l.length := by simp [j,l]
        by_cases h : t = i
        · subst t; simp [σ, ψ, hi, hj]
        by_cases h' : t = j
        · subst t; simp [σ, ψ, hi, hj]
        rw [show σ t = t from Equiv.swap_apply_of_ne_of_ne h h']
      have he : (fun t => L'.get (Fin.cast e.symm t)) = fun t => L.get (σ t) := by
        exact get_adjacent_transposition pre post x y b i j rfl rfl e
      have hi : L.get i = y := by
        simp [L, l, i, List.get_eq_getElem, List.getElem_append_right]
      have hj : L.get j = x := by
        simp [L, l, j, List.get_eq_getElem, List.getElem_append_right]
      have hh : ∀ t : Fin L.length, ∃ r, PureDegree r (L.get t) ∧
          (t = i → r = q) ∧ (t = j → r = p) := by
        intro t
        have ne : i ≠ j := by simp [i,j]
        by_cases h : t = i
        · subst t; exact ⟨q, hi.symm ▸ hy, fun _ => rfl, fun h => (ne h).elim⟩
        by_cases h' : t = j
        · subst t; exact ⟨p, hj.symm ▸ hx, fun h => (ne h.symm).elim, fun _ => rfl⟩
        suffices h₀ : ∃ r, PureDegree r (L.get t) by
          obtain ⟨r, hr⟩ := h₀
          exact ⟨r, hr, fun e => (h e).elim, fun e => (h' e).elim⟩
        have hall : ∀ z ∈ L, ∃ r, PureDegree r z := by
          intro z hz
          simp only [L, l, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with (hz | rfl | rfl | hz) | rfl
          · exact hpre z hz
          · exact ⟨q, hy⟩
          · exact ⟨p, hx⟩
          · exact hpost z hz
          · exact hb
        exact hall _ (List.get_mem L t)
      choose r hr using hh
      have hr' : L.get = fun t => DirectSum.of
          (fun n => ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) n))
          (r t) (L.get t (r t)) := funext fun t => (hr t).1.eq_component
      have hp : IsGeometricBorelDescendantValue Y L.length d L.get ψ (C d k l b) :=
        hin.2 d k l b
      have hq := IsGeometricBorelDescendantValue.cast_fin Y e d L'.get
        (fun t => if t.val = l'.length then k else 0) _ (hin.2 d k l' b)
      simp only [Fin.val_cast, el, he] at hq
      rw [hr'] at hp
      have hq' : IsGeometricBorelDescendantValue Y L.length d (fun t => L.get (σ t)) ψ
          (C d k l' b) := hq
      rw [hr'] at hq'
      have hs := geometricBorelDescendantValue_perm_unique Y borelLambda_aeval_punit_injective
        L.length d σ r (fun t => L.get t (r t)) ψ hψ _ _ (hstage_perm _ d i j rfl) hp hq'
      have hsign : Polynomial.C ((bulkKoszulSign (fun t => (r t : ℤ)) σ : ℤ) : ℂ) =
          (-1 : Polynomial ℂ) ^ (p*q) := by
        rw [bulkKoszulSign_swap_adjacent _ i j rfl, (hr i).2.1 rfl, (hr j).2.2 rfl]
        by_cases h : Odd (p*q)
        · obtain ⟨h₁,h₂⟩ := Nat.odd_mul.mp h
          simp [h.neg_one_pow, Int.odd_natCast, h₁, h₂]
        · have hn : ¬ (Odd q ∧ Odd p) := fun h' => h (Nat.odd_mul.mpr h'.symm)
          simp [Int.odd_natCast, hn, (Nat.not_odd_iff_even.mp h).neg_one_pow]
      rw [hsign] at hs
      exact hs
    · intro u v a b ha hb
      have h₁ := add (pre ++ x :: y :: u) v a b
      have h₂ := add (pre ++ y :: x :: u) v a b
      simp only [List.append_assoc, List.cons_append] at h₁ h₂
      rw [h₁, h₂, smul_add, ha, hb]
  · intro u v a b ha hb
    simp only [List.append_assoc, List.cons_append] at ha hb ⊢
    rw [add, add, smul_add, ha, hb]

end HodgeAtoms
