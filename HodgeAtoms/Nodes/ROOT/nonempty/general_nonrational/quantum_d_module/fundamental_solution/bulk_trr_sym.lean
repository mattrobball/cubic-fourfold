module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_qde_trr_plug
import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs.cor_complex
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs

import TauCeti.Data.Fin.Tuple.Basic

public section
open AlgebraicGeometry CategoryTheory
namespace HodgeAtoms
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- Adjacent symmetry for the list of primary insertions at every final cotangent power. -/
theorem ordinaryCor_hsymList_of_adjacent (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom] {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (odd : Fin N → Bool)
    (hodd : ∀ t, odd t = decide (deg t % 2 = 1))
    (hb : ∀ t, ∃ x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (deg t)),
      b t = DirectSum.of _ (deg t) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (d : effectiveNumericalCurveClasses Y.structureMap)
    (hswap : ∀ (n : ℕ) (a b : Fin n), b.val = a.val + 1 →
      ∀ (p ds : Fin n → ℕ) (v : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ),
        (∀ i, ∃ z, v i = DirectSum.of _ (ds i) z) →
        complexDescendantCorrelator Y n p d v =
          (if Odd (ds a) ∧ Odd (ds b) then (-1 : ℂ) else 1) *
            complexDescendantCorrelator Y n (p ∘ Equiv.swap a b) d (v ∘ Equiv.swap a b))
    (k : ℕ) (l : List (Fin N ⊕ Fin N)) (x y : Fin N ⊕ Fin N) (r : List (Fin N ⊕ Fin N)) :
    cor d k ((l ++ x :: y :: r).map (Sum.elim (fun e => B.symm (b.coord e)) ⇑b)) =
      ((-1 : ℂ) ^ (if (Sum.elim odd odd) x ∧ (Sum.elim odd odd) y then 1 else 0)) •
        cor d k ((l ++ y :: x :: r).map (Sum.elim (fun e => B.symm (b.coord e)) ⇑b)) := by
  classical
  let J := Fin N ⊕ Fin N
  have words (l : List J) :
      ∃ (n : ℕ) (w : Fin n → J) (a c : Fin n),
        c.val = a.val + 1 ∧ w a = x ∧ w c = y ∧
        List.ofFn w = l ++ x :: y :: r ∧
        List.ofFn (w ∘ Equiv.swap a c) = l ++ y :: x :: r := by
    induction l with
    | nil =>
      let w : Fin (r.length+2) → J := Fin.cons x (Fin.cons y r.get)
      have h : w ∘ Equiv.swap 0 (Fin.succ 0) = Fin.cons y (Fin.cons x r.get) := by
        funext j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp only [w, Function.comp_apply, Equiv.swap_apply_left, Fin.cons_succ, Fin.cons_zero]
        refine Fin.cases ?_ (fun i => ?_) i
        · simp only [w, Function.comp_apply, Equiv.swap_apply_right, Fin.cons_succ, Fin.cons_zero]
        simp only [w, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne
          (Fin.succ_ne_zero i.succ) (mt Fin.succ_inj.mp (Fin.succ_ne_zero i)), Fin.cons_succ]
      refine ⟨_,w,0,Fin.succ 0,rfl,?_,?_,?_,?_⟩
      · simp only [w, Fin.cons_zero]
      · simp only [w, Fin.cons_succ, Fin.cons_zero]
      · simp only [w, List.ofFn_cons, List.ofFn_get, List.nil_append]
      · rw [h, List.ofFn_cons, List.ofFn_cons, List.ofFn_get, List.nil_append]
    | cons u l ih =>
      obtain ⟨n,w,a,c,h,ha,hc,hw,hw'⟩ := ih
      exact ⟨n+1, Fin.cons u w,a.succ,c.succ,congrArg Nat.succ h,
        (Fin.cons_succ ..).trans ha, (Fin.cons_succ ..).trans hc,
        by rw [List.ofFn_cons, hw, List.cons_append],
        by rw [Fin.cons_comp_swap_succ, List.ofFn_cons, hw', List.cons_append]⟩
  obtain ⟨hle,hdual,-⟩ := ordinaryPairing_dual_properties Y b deg hb B cor hIn
  obtain ⟨g,hg⟩ := ordinaryCor_homog_snoc Y b deg hb B hdual
  let ins := Sum.elim (fun e => B.symm (b.coord e)) ⇑b
  let δ := Sum.elim (fun e => 2 * TopologicalSpace.dim Y.over.left - deg e) deg
  have ho : ∀ j, Odd (δ j) ↔ Sum.elim odd odd j = true :=
    ordinaryCor_ridx_odd Y deg odd hodd hle
  obtain ⟨n,w,a,c,hac,hw,hc,h₁',h₂'⟩ := words l
  let τ := Equiv.swap a c
  let σ := Equiv.swap a.castSucc c.castSucc
  apply b.ext
  intro t
  let X := ins ∘ w
  let v : Fin (n+1) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ := Fin.snoc X (b t)
  let pow : Fin (n+1) → ℕ := Fin.snoc (fun _ : Fin n => 0) k
  let ds : Fin (n+1) → ℕ := Fin.snoc (δ ∘ w) (deg t)
  have hv : ∀ i, ∃ z, v i = DirectSum.of _ (ds i) z := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · unfold v ds
      rw [Fin.snoc_last, Fin.snoc_last]
      exact hb t
    · unfold v ds
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact ⟨g (w j),hg (w j)⟩
  have hp : pow ∘ σ = pow := Fin.snoc_comp_swap_castSucc (fun _ => 0) k a c
  have hv' : v ∘ σ = Fin.snoc (X ∘ τ) (b t) := Fin.snoc_comp_swap_castSucc X (b t) a c
  have h := hswap _ a.castSucc c.castSucc hac pow ds v hv
  rw [hp,hv'] at h
  have h₁ : (l ++ x :: y :: r).map ins = List.ofFn X := by rw [← h₁', List.map_ofFn]
  have h₂ : (l ++ y :: x :: r).map ins = List.ofFn (X ∘ τ) := by
    rw [← h₂', List.map_ofFn] <;> rfl
  rw [LinearMap.smul_apply, h₁, h₂, ordinaryCorrelator_eq_complexDescendantCorrelator Y B cor hIn,
    ordinaryCorrelator_eq_complexDescendantCorrelator Y B cor hIn]
  simp only [ds, Fin.snoc_castSucc, Function.comp_apply, hw, hc, ho] at h
  rw [smul_eq_mul]
  by_cases hp' : Sum.elim odd odd x = true ∧ Sum.elim odd odd y = true
  · rw [if_pos hp', pow_one]
    rw [if_pos hp'] at h
    exact h
  · rw [if_neg hp', pow_zero]
    rw [if_neg hp'] at h
    exact h

end HodgeAtoms
