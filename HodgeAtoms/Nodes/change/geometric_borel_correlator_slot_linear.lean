module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value_add
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value_smul
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.lambda_power

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- The last-mark descendant covectors identified by their geometric values are additive
and `ℂ[λ]`-homogeneous in each primary insertion slot. -/
@[blueprint "geometric_borel_correlator_slot_linear"]
theorem geometricBorelCorrelator_slot_linear
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (pairing : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (correlator : effectiveNumericalCurveClasses Y.structureMap → ℕ → List H →
        Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs Y pairing correlator →
      (∀ (d : effectiveNumericalCurveClasses Y.structureMap) (k : ℕ) (pre : List H)
        (x y : H) (rest : List H),
        correlator d k (pre ++ (x + y) :: rest) =
          correlator d k (pre ++ x :: rest) + correlator d k (pre ++ y :: rest)) ∧
      ∀ (d : effectiveNumericalCurveClasses Y.structureMap) (k : ℕ) (pre : List H)
        (p : Polynomial ℂ) (x : H) (rest : List H),
        correlator d k (pre ++ (p • x) :: rest) =
          p • correlator d k (pre ++ x :: rest) := by
  classical
  intro H
  letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro pairing correlator hinputs
  have hinj : Function.Injective (Polynomial.aeval (R := ℂ) (borelLambda PUnit.{1} ℂ)) := by
    intro p q hpq
    have hsub : Polynomial.aeval (R := ℂ) (borelLambda PUnit.{1} ℂ) (p - q) = 0 := by
      rw [map_sub, hpq, sub_self]
    have hzero : p - q = 0 := by
      by_contra hne
      have hcoeff : ∃ r, (p - q).coeff r ≠ 0 := by
        by_contra h
        push_neg at h
        exact hne (Polynomial.ext fun r => by rw [h r]; simp)
      obtain ⟨r, hr⟩ := hcoeff
      have hne' := aeval_borelLambda_punit_component_ne_zero (p - q) r hr
      rw [hsub] at hne'
      exact hne' (by simp)
    exact sub_eq_zero.mp hzero
  have hvalUnique : ∀ {n : ℕ} {d : effectiveNumericalCurveClasses Y.structureMap}
      {v : Fin n → H} {a : Fin n → ℕ} {p q : Polynomial ℂ},
      IsGeometricBorelDescendantValue Y n d v a p →
      IsGeometricBorelDescendantValue Y n d v a q → p = q := by
    intro n d v a p q hp hq
    obtain ⟨⟨stages, mark, compat, h⟩, _⟩ := hp
    exact hinj (h.trans (hq.2 stages mark compat).symm)
  -- list bookkeeping, over an arbitrary type
  have listGetLastEq : ∀ {α : Type} (pre rest : List α) (x y b : α) {i : ℕ}
      (h1 : i < ((pre ++ x :: rest) ++ [b]).length)
      (h2 : i < ((pre ++ y :: rest) ++ [b]).length) (hi : i ≠ pre.length),
      ((pre ++ x :: rest) ++ [b])[i] = ((pre ++ y :: rest) ++ [b])[i] := by
    intro α pre rest x y b i h1 h2 hi
    have hlen : (pre ++ x :: rest).length = (pre ++ y :: rest).length := by simp
    rw [List.getElem_append, List.getElem_append]
    by_cases hx : i < (pre ++ x :: rest).length
    · rw [dif_pos hx]
      have hy : i < (pre ++ y :: rest).length := hlen ▸ hx
      rw [dif_pos hy]
      rw [List.getElem_append, List.getElem_append]
      by_cases hj : i < pre.length
      · rw [dif_pos hj, dif_pos hj]
      · rw [dif_neg hj, dif_neg hj]
        have hpos : i - pre.length ≠ 0 := by omega
        rw [List.getElem_cons, List.getElem_cons]
        simp only [hpos, ↓reduceDIte]
    · rw [dif_neg hx]
      have hy : ¬ i < (pre ++ y :: rest).length := by omega
      rw [dif_neg hy]
      have hidx : i - (pre ++ x :: rest).length = i - (pre ++ y :: rest).length := by rw [hlen]
      exact getElem_congr_idx hidx
  have listGetUpdate : ∀ {α : Type} [DecidableEq α] (pre rest : List α) (x z b : α)
      (j : Fin ((pre ++ x :: rest) ++ [b]).length),
      ((pre ++ z :: rest) ++ [b]).get (Fin.cast (by simp) j) =
        Function.update (((pre ++ x :: rest) ++ [b]).get) ⟨pre.length, by simp⟩ z j := by
    intro α _ pre rest x z b j
    rw [List.get_eq_getElem, Function.update_apply]
    by_cases h : j = (⟨pre.length, by simp⟩ : Fin ((pre ++ x :: rest) ++ [b]).length)
    · subst h
      rw [ite_eq_left rfl]
      show ((pre ++ z :: rest) ++ [b])[pre.length] = z
      rw [List.getElem_append_left (by simp)]
      rw [List.getElem_append_right (by simp)]
      simp
    · rw [ite_eq_right h]
      show ((pre ++ z :: rest) ++ [b])[(j : ℕ)] = ((pre ++ x :: rest) ++ [b])[(j : ℕ)]
      exact (listGetLastEq pre rest x z b j.2 (by simpa using j.2)
        (fun hh => h (Fin.ext hh))).symm
  have listGetMid : ∀ {α : Type} (pre rest : List α) (x b : α),
      ((pre ++ x :: rest) ++ [b]).get ⟨pre.length, by simp⟩ = x := by
    intro α pre rest x b
    rw [List.get_eq_getElem]
    rw [List.getElem_append_left (by simp)]
    rw [List.getElem_append_right (by simp)]
    simp
  have hcastIsGeom : ∀ {n m : ℕ} (h : n = m) {d : effectiveNumericalCurveClasses Y.structureMap}
      {v : Fin n → H} {a : Fin n → ℕ} {p : Polynomial ℂ},
      IsGeometricBorelDescendantValue Y n d v a p →
      IsGeometricBorelDescendantValue Y m d (fun j => v (Fin.cast h.symm j))
        (fun j => a (Fin.cast h.symm j)) p := by
    intro n m h d v a p hp
    subst h
    simpa using hp
  have hAdd : ∀ (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap)
      (v w : Fin n → H) (a : Fin n → ℕ) (i : Fin n) (p q : Polynomial ℂ),
      IsGeometricBorelDescendantValue Y n d v a p →
      IsGeometricBorelDescendantValue Y n d w a q →
      (∀ j, j ≠ i → w j = v j) →
      IsGeometricBorelDescendantValue Y n d (Function.update v i (v i + w i)) a (p + q) :=
    geometricBorelDescendantValue_add Y
  have hSmul : ∀ (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap)
      (v : Fin n → H) (a : Fin n → ℕ) (i : Fin n) (r : Polynomial ℂ) (p : Polynomial ℂ),
      IsGeometricBorelDescendantValue Y n d v a p →
      IsGeometricBorelDescendantValue Y n d (Function.update v i (r • v i)) a (r * p) :=
    geometricBorelDescendantValue_smul Y
  constructor
  · intro d k pre x y rest
    apply LinearMap.ext
    intro b
    rw [LinearMap.add_apply]
    let N : ℕ := ((pre ++ x :: rest) ++ [b]).length
    have h12 : N = ((pre ++ y :: rest) ++ [b]).length := by
      simp only [N, List.length_append, List.length_cons]
    have h13 : N = ((pre ++ (x + y) :: rest) ++ [b]).length := by
      simp only [N, List.length_append, List.length_cons]
    have hxy : (pre ++ x :: rest).length = (pre ++ y :: rest).length := by
      simp only [List.length_append, List.length_cons]
    have hxz : (pre ++ x :: rest).length = (pre ++ (x + y) :: rest).length := by
      simp only [List.length_append, List.length_cons]
    let i0 : Fin N := ⟨pre.length, by simp [N]⟩
    let a1 : Fin N → ℕ := fun i => if i.val = (pre ++ x :: rest).length then k else 0
    let v : Fin N → H := ((pre ++ x :: rest) ++ [b]).get
    let w : Fin N → H := fun j => ((pre ++ y :: rest) ++ [b]).get (Fin.cast h12 j)
    let vs : Fin N → H := fun j => ((pre ++ (x + y) :: rest) ++ [b]).get (Fin.cast h13 j)
    have hmid1 : v i0 = x := listGetMid pre rest x b
    have hmid2 : w i0 = y := listGetMid pre rest y b
    have hupd : Function.update v i0 (v i0 + w i0) = vs := by
      rw [hmid1, hmid2]
      funext j
      exact (listGetUpdate pre rest x (x + y) b j).symm
    have hw : ∀ j, j ≠ i0 → w j = v j := by
      intro j hj
      exact (listGetUpdate pre rest x y b j).trans (Function.update_of_ne hj y v)
    have hx : IsGeometricBorelDescendantValue Y N d v a1
        (correlator d k (pre ++ x :: rest) b) :=
      hinputs.2 d k (pre ++ x :: rest) b
    have hy : IsGeometricBorelDescendantValue Y N d w a1
        (correlator d k (pre ++ y :: rest) b) := by
      have h0 := hcastIsGeom h12.symm (hinputs.2 d k (pre ++ y :: rest) b)
      simpa only [w, a1, hxy, Fin.val_cast] using h0
    have hs : IsGeometricBorelDescendantValue Y N d vs a1
        (correlator d k (pre ++ (x + y) :: rest) b) := by
      have h0 := hcastIsGeom h13.symm (hinputs.2 d k (pre ++ (x + y) :: rest) b)
      simpa only [vs, a1, hxz, Fin.val_cast] using h0
    have hsum := hAdd N d v w a1 i0 _ _ hx hy hw
    rw [hupd] at hsum
    exact (hvalUnique hsum hs).symm
  · intro d k pre p x rest
    apply LinearMap.ext
    intro b
    rw [LinearMap.smul_apply, smul_eq_mul]
    let N : ℕ := ((pre ++ x :: rest) ++ [b]).length
    have h1 : N = ((pre ++ (p • x) :: rest) ++ [b]).length := by
      simp only [N, List.length_append, List.length_cons]
    have hxz : (pre ++ x :: rest).length = (pre ++ (p • x) :: rest).length := by
      simp only [List.length_append, List.length_cons]
    let i0 : Fin N := ⟨pre.length, by simp [N]⟩
    let a1 : Fin N → ℕ := fun i => if i.val = (pre ++ x :: rest).length then k else 0
    let v : Fin N → H := ((pre ++ x :: rest) ++ [b]).get
    let vs : Fin N → H := fun j => ((pre ++ (p • x) :: rest) ++ [b]).get (Fin.cast h1 j)
    have hmid1 : v i0 = x := listGetMid pre rest x b
    have hupd : Function.update v i0 (p • v i0) = vs := by
      rw [hmid1]
      funext j
      exact (listGetUpdate pre rest x (p • x) b j).symm
    have hs : IsGeometricBorelDescendantValue Y N d vs a1
        (correlator d k (pre ++ (p • x) :: rest) b) := by
      have h0 := hcastIsGeom h1.symm (hinputs.2 d k (pre ++ (p • x) :: rest) b)
      simpa only [vs, a1, hxz, Fin.val_cast] using h0
    have hsm := hSmul N d v a1 i0 p (correlator d k (pre ++ x :: rest) b)
      (hinputs.2 d k (pre ++ x :: rest) b)
    rw [hupd] at hsm
    exact (hvalUnique hsm hs).symm

end HodgeAtoms
