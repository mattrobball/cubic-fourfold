module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometricBorelDescendantCorrelator
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value_add
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value_smul

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

variable (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
  [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]

/-- Geometric Borel descendant values are unchanged when the marking vector is
reindexed along an equality of its arity. -/
theorem IsGeometricBorelDescendantValue.cast_fin
    {n m : ℕ} (h : n = m)
    (d : effectiveNumericalCurveClasses Y.structureMap)
    (v : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (a : Fin n → ℕ) (p : Polynomial ℂ)
    (hp : IsGeometricBorelDescendantValue Y n d v a p) :
    IsGeometricBorelDescendantValue Y m d
      (fun i => v (Fin.cast h.symm i)) (fun i => a (Fin.cast h.symm i)) p := by
  cases h
  simpa using hp

/-- The geometric Borel correlator is additive in any insertion slot. -/
theorem correlator_slot_add_at :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (C : effectiveNumericalCurveClasses Y.structureMap → ℕ → List H → Module.Dual (Polynomial ℂ) H)
      (_hin : ∀ (d : effectiveNumericalCurveClasses Y.structureMap) (k : ℕ) (xs : List H) (b : H),
        IsGeometricBorelDescendantValue Y (xs ++ [b]).length d (xs ++ [b]).get
          (fun i => if i.val = xs.length then k else 0) (C d k xs b))
      (_inj : Function.Injective (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ)))
      (d : effectiveNumericalCurveClasses Y.structureMap) (k : ℕ)
      (pre post : List H) (x x' : H),
      C d k (pre ++ (x + x') :: post) = C d k (pre ++ x :: post) + C d k (pre ++ x' :: post) := by
  intro H
  letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro C hin inj d k pre post x x'
  classical
  refine LinearMap.ext fun b => ?_
  let L0 : List H := (pre ++ (x + x') :: post) ++ [b]
  let L1 : List H := (pre ++ x :: post) ++ [b]
  let L2 : List H := (pre ++ x' :: post) ++ [b]
  have h10 : L1.length = L0.length := by simp [L0, L1]
  have h20 : L2.length = L0.length := by simp [L0, L2]
  have hlen1 : (pre ++ x :: post).length = (pre ++ (x + x') :: post).length := by simp
  have hlen2 : (pre ++ x' :: post).length = (pre ++ (x + x') :: post).length := by simp
  let j0 : Fin L0.length := ⟨pre.length, by simp [L0]⟩
  let ψ0 : Fin L0.length → ℕ :=
    fun i => if i.val = (pre ++ (x + x') :: post).length then k else 0
  let v1 : Fin L0.length → H := fun i => L1.get (Fin.cast h10.symm i)
  let v2 : Fin L0.length → H := fun i => L2.get (Fin.cast h20.symm i)
  have hV0 : IsGeometricBorelDescendantValue Y L0.length d L0.get ψ0
      (C d k (pre ++ (x + x') :: post) b) := by
    have h := hin d k (pre ++ (x + x') :: post) b
    exact h
  have hV1 : IsGeometricBorelDescendantValue Y L0.length d v1 ψ0
      (C d k (pre ++ x :: post) b) := by
    have h := hin d k (pre ++ x :: post) b
    have hc := IsGeometricBorelDescendantValue.cast_fin (Y := Y) (h := h10) d L1.get
      (fun i => if i.val = (pre ++ x :: post).length then k else 0)
      (C d k (pre ++ x :: post) b) h
    have hfun : (fun i : Fin L0.length =>
        (fun j : Fin L1.length => if j.val = (pre ++ x :: post).length then k else 0)
          (Fin.cast h10.symm i)) = ψ0 := by
      funext i
      simp only [ψ0]
      rw [Fin.val_cast, hlen1]
    rw [hfun] at hc
    exact hc
  have hV2 : IsGeometricBorelDescendantValue Y L0.length d v2 ψ0
      (C d k (pre ++ x' :: post) b) := by
    have h := hin d k (pre ++ x' :: post) b
    have hc := IsGeometricBorelDescendantValue.cast_fin (Y := Y) (h := h20) d L2.get
      (fun i => if i.val = (pre ++ x' :: post).length then k else 0)
      (C d k (pre ++ x' :: post) b) h
    have hfun : (fun i : Fin L0.length =>
        (fun j : Fin L2.length => if j.val = (pre ++ x' :: post).length then k else 0)
          (Fin.cast h20.symm i)) = ψ0 := by
      funext i
      simp only [ψ0]
      rw [Fin.val_cast, hlen2]
    rw [hfun] at hc
    exact hc
  have hL0len : L0.length = pre.length + post.length + 2 := by
    simp only [L0, List.length_append, List.length_cons, List.length_nil]
    omega
  have hL1len : L1.length = pre.length + post.length + 2 := by
    simp only [L1, List.length_append, List.length_cons, List.length_nil]
    omega
  have hL2len : L2.length = pre.length + post.length + 2 := by
    simp only [L2, List.length_append, List.length_cons, List.length_nil]
    omega
  have hlen_any : ∀ q : H, ((pre ++ q :: post) ++ [b]).length = pre.length + post.length + 2 := by
    intro q
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have hget_same : ∀ (q1 q2 : H) (t : ℕ) (ht : t < pre.length + post.length + 2),
      t ≠ pre.length →
      ((pre ++ q1 :: post) ++ [b])[t]'(by rw [hlen_any q1]; exact ht) =
      ((pre ++ q2 :: post) ++ [b])[t]'(by rw [hlen_any q2]; exact ht) := by
    intro q1 q2 t ht hne
    by_cases hpre : t < pre.length
    · have h1 : ((pre ++ q1 :: post) ++ [b])[t]'(by rw [hlen_any q1]; exact ht) =
          (pre ++ q1 :: post)[t]'(by simp [List.length_append, List.length_cons]; omega) :=
        List.getElem_append_left (as := pre ++ q1 :: post) (bs := [b]) (i := t)
          (by simp [List.length_append, List.length_cons]; omega)
      have h2 : ((pre ++ q2 :: post) ++ [b])[t]'(by rw [hlen_any q2]; exact ht) =
          (pre ++ q2 :: post)[t]'(by simp [List.length_append, List.length_cons]; omega) :=
        List.getElem_append_left (as := pre ++ q2 :: post) (bs := [b]) (i := t)
          (by simp [List.length_append, List.length_cons]; omega)
      have e1 : (pre ++ q1 :: post)[t]'(by simp [List.length_append, List.length_cons]; omega) =
          pre[t]'(by omega) :=
        List.getElem_append_left (as := pre) (bs := q1 :: post) (i := t) hpre
      have e2 : (pre ++ q2 :: post)[t]'(by simp [List.length_append, List.length_cons]; omega) =
          pre[t]'(by omega) :=
        List.getElem_append_left (as := pre) (bs := q2 :: post) (i := t) hpre
      rw [h1, h2, e1, e2]
    · by_cases hmid : t < pre.length + post.length + 1
      · have hpre_le : pre.length ≤ t := by omega
        have hltq1 : t < (pre ++ q1 :: post).length := by
          simp only [List.length_append, List.length_cons]; omega
        have hltq2 : t < (pre ++ q2 :: post).length := by
          simp only [List.length_append, List.length_cons]; omega
        have h1 : ((pre ++ q1 :: post) ++ [b])[t]'(by rw [hlen_any q1]; exact ht) =
            (pre ++ q1 :: post)[t]'(hltq1) :=
          List.getElem_append_left (as := pre ++ q1 :: post) (bs := [b]) (i := t) hltq1
        have h2 : ((pre ++ q2 :: post) ++ [b])[t]'(by rw [hlen_any q2]; exact ht) =
            (pre ++ q2 :: post)[t]'(hltq2) :=
          List.getElem_append_left (as := pre ++ q2 :: post) (bs := [b]) (i := t) hltq2
        have e1 : (pre ++ q1 :: post)[t]'(hltq1) =
            (q1 :: post)[t - pre.length]'(by
              simp only [List.length_cons]; omega) :=
          List.getElem_append_right (as := pre) (bs := q1 :: post) (i := t) hpre_le
        have e2 : (pre ++ q2 :: post)[t]'(hltq2) =
            (q2 :: post)[t - pre.length]'(by
              simp only [List.length_cons]; omega) :=
          List.getElem_append_right (as := pre) (bs := q2 :: post) (i := t) hpre_le
        have hne0 : t - pre.length ≠ 0 := by omega
        have f1 : (q1 :: post)[t - pre.length]'(by simp only [List.length_cons]; omega) =
            post[t - pre.length - 1]'(by omega) := by
          rw [List.getElem_cons, dite_eq_right hne0]
        have f2 : (q2 :: post)[t - pre.length]'(by simp only [List.length_cons]; omega) =
            post[t - pre.length - 1]'(by omega) := by
          rw [List.getElem_cons, dite_eq_right hne0]
        calc ((pre ++ q1 :: post) ++ [b])[t]'(by rw [hlen_any q1]; exact ht)
            = post[t - pre.length - 1]'(by omega) := h1.trans (e1.trans f1)
          _ = ((pre ++ q2 :: post) ++ [b])[t]'(by rw [hlen_any q2]; exact ht) :=
              (h2.trans (e2.trans f2)).symm
      · have htlast : t = pre.length + post.length + 1 := by omega
        have hlenq1 : (pre ++ q1 :: post).length = pre.length + post.length + 1 := by
          simp only [List.length_append, List.length_cons]; omega
        have hlenq2 : (pre ++ q2 :: post).length = pre.length + post.length + 1 := by
          simp only [List.length_append, List.length_cons]; omega
        have h1 : ((pre ++ q1 :: post) ++ [b])[t]'(by rw [hlen_any q1]; exact ht) = b := by
          have hge : (pre ++ q1 :: post).length ≤ t := by omega
          have hz : t - (pre ++ q1 :: post).length = 0 := by omega
          have step : ((pre ++ q1 :: post) ++ [b])[t]'(by rw [hlen_any q1]; exact ht) =
              ([b])[t - (pre ++ q1 :: post).length]'(by rw [show ([b]).length = 1 from rfl]; omega) :=
            List.getElem_append_right (as := pre ++ q1 :: post) (bs := [b]) (i := t) hge
          rw [step, List.getElem_cons, dite_eq_left hz]
        have h2 : ((pre ++ q2 :: post) ++ [b])[t]'(by rw [hlen_any q2]; exact ht) = b := by
          have hge : (pre ++ q2 :: post).length ≤ t := by omega
          have hz : t - (pre ++ q2 :: post).length = 0 := by omega
          have step : ((pre ++ q2 :: post) ++ [b])[t]'(by rw [hlen_any q2]; exact ht) =
              ([b])[t - (pre ++ q2 :: post).length]'(by rw [show ([b]).length = 1 from rfl]; omega) :=
            List.getElem_append_right (as := pre ++ q2 :: post) (bs := [b]) (i := t) hge
          rw [step, List.getElem_cons, dite_eq_left hz]
        rw [h1, h2]
  have hcompat01 : ∀ i : Fin L0.length, i ≠ j0 → v1 i = L0.get i := by
    intro i hi
    have hne : i.val ≠ pre.length := by
      intro h
      exact hi (Fin.ext h)
    have hiLt : i.val < L0.length := i.isLt
    have htv : i.val < pre.length + post.length + 2 := by omega
    have e1 : v1 i = L1[i.val]'(by omega) := by
      simp only [v1, List.get_eq_getElem, Fin.val_cast]
    have e0 : L0.get i = L0[i.val]'(by omega) := by
      simp only [List.get_eq_getElem]
    rw [e1, e0]
    exact hget_same x (x + x') i.val htv hne
  have hcompat02 : ∀ i : Fin L0.length, i ≠ j0 → v2 i = L0.get i := by
    intro i hi
    have hne : i.val ≠ pre.length := by
      intro h
      exact hi (Fin.ext h)
    have hiLt : i.val < L0.length := i.isLt
    have htv : i.val < pre.length + post.length + 2 := by omega
    have e2 : v2 i = L2[i.val]'(by omega) := by
      simp only [v2, List.get_eq_getElem, Fin.val_cast]
    have e0 : L0.get i = L0[i.val]'(by omega) := by
      simp only [List.get_eq_getElem]
    rw [e2, e0]
    exact hget_same x' (x + x') i.val htv hne
  have hxj : v1 j0 = x := by
    have hiLt : pre.length < L0.length := by omega
    have e1 : v1 j0 = L1[pre.length]'(by omega) := by
      simp only [v1, j0, List.get_eq_getElem, Fin.val_cast]
    rw [e1]
    have hlt1 : pre.length < (pre ++ x :: post).length := by
      simp only [List.length_append, List.length_cons]; omega
    rw [List.getElem_append_left (as := pre ++ x :: post) (bs := [b]) (i := pre.length) hlt1]
    rw [List.getElem_append_right (as := pre) (bs := x :: post) (i := pre.length) (le_refl _)]
    simp
  have hxj' : v2 j0 = x' := by
    have hiLt : pre.length < L0.length := by omega
    have e2 : v2 j0 = L2[pre.length]'(by omega) := by
      simp only [v2, j0, List.get_eq_getElem, Fin.val_cast]
    rw [e2]
    have hlt2 : pre.length < (pre ++ x' :: post).length := by
      simp only [List.length_append, List.length_cons]; omega
    rw [List.getElem_append_left (as := pre ++ x' :: post) (bs := [b]) (i := pre.length) hlt2]
    rw [List.getElem_append_right (as := pre) (bs := x' :: post) (i := pre.length) (le_refl _)]
    simp
  have hx0 : L0.get j0 = x + x' := by
    have hiLt : pre.length < L0.length := by omega
    have e0 : L0.get j0 = L0[pre.length]'(by omega) := by
      simp only [j0, List.get_eq_getElem]
    rw [e0]
    have hlt0 : pre.length < (pre ++ (x + x') :: post).length := by
      simp only [List.length_append, List.length_cons]; omega
    rw [List.getElem_append_left (as := pre ++ (x + x') :: post) (bs := [b]) (i := pre.length) hlt0]
    rw [List.getElem_append_right (as := pre) (bs := (x + x') :: post) (i := pre.length) (le_refl _)]
    simp
  have hcompat12 : ∀ j : Fin L0.length, j ≠ j0 → v2 j = v1 j := by
    intro j hj
    rw [hcompat02 j hj, hcompat01 j hj]
  have hupdate : Function.update v1 j0 (v1 j0 + v2 j0) = L0.get := by
    funext i
    by_cases hi : i = j0
    · subst hi
      simp only [Function.update_self, hxj, hxj', hx0]
    · rw [Function.update_of_ne hi]
      exact hcompat01 i hi
  have hadd := geometricBorelDescendantValue_add Y L0.length d v1 v2 ψ0 j0
    (C d k (pre ++ x :: post) b) (C d k (pre ++ x' :: post) b) hV1 hV2 hcompat12
  rw [hupdate] at hadd
  have hfin := geometricBorelDescendantValue_unique Y inj L0.length d L0.get ψ0
    (C d k (pre ++ (x + x') :: post) b)
    (C d k (pre ++ x :: post) b + C d k (pre ++ x' :: post) b)
    hV0 hadd
  simpa only [LinearMap.add_apply] using hfin

end HodgeAtoms
