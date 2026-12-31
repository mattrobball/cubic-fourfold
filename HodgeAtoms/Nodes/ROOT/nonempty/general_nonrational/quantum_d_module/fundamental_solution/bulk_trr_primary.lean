module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_qde_trr_plug
import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs.cor_complex
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs

import TauCeti.Data.Fin.Tuple.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_trr_rotate

public section
open AlgebraicGeometry CategoryTheory
namespace HodgeAtoms
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- Move the third insertion in the primary TRR factor to its final test slot. -/
theorem ordinaryCor_primary_trr_of_adjacent (Y : SmoothProjectiveComplexVariety)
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
    (n : ℕ) (w : Fin n → Fin N) (e i t : Fin N) :
    complexDescendantCorrelator Y (n+3) (fun _ => 0) d
        (Fin.cons (B.symm (b.coord e)) (Fin.cons (b i) (Fin.cons (b t) (b ∘ w)))) =
      (-1 : ℂ) ^ (if odd t then (List.ofFn w).countP odd else 0) *
        cor d 0 (B.symm (b.coord e) :: b i :: (List.ofFn w).map b) (b t) := by
  classical
  obtain ⟨-,hdual,-⟩ := ordinaryPairing_dual_properties Y b deg hb B cor hIn
  let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  let u := B.symm (b.coord e)
  let F (v : Fin (n+1) → Fin N) :=
    complexDescendantCorrelator Y (n+3) (fun _ => 0) d
      (Fin.cons u (Fin.cons (b i) (b ∘ v)))
  have hs : ∀ (v : Fin (n+1) → Fin N) (a c : Fin (n+1)), c.val = a.val + 1 →
      F v = (if odd (v a) ∧ odd (v c) then (-1 : ℂ) else 1) * F (v ∘ Equiv.swap a c) := by
    intro v a c hac
    let ds : Fin (n+3) → ℕ := Fin.cons (2 * TopologicalSpace.dim Y.over.left - deg e)
      (Fin.cons (deg i) (deg ∘ v))
    let x : Fin (n+3) → H := Fin.cons u (Fin.cons (b i) (b ∘ v))
    have hx : ∀ j, ∃ z, x j = DirectSum.of _ (ds j) z := by
      intro j
      refine Fin.cases ?_ (fun l => ?_) j
      · simp only [ds, x, Fin.cons_zero]; exact hdual e
      refine Fin.cases ?_ (fun m => ?_) l
      · simp only [ds, x, Fin.cons_zero, Fin.cons_succ]; exact hb i
      simp only [ds, x, Fin.cons_succ]; exact hb (v m)
    have ho (j : Fin N) : Odd (deg j) ↔ odd j = true := by
      rw [hodd, decide_eq_true_eq, Nat.odd_iff]
    have h := hswap _ a.succ.succ c.succ.succ (congrArg Nat.succ (congrArg Nat.succ hac))
      (fun _ => 0) ds x hx
    simp only [ds, x, Fin.cons_succ, Function.comp_apply, ho, Fin.cons_comp_swap_succ] at h
    exact h
  have h := bulkTRR_rotate_of_adjacent odd n F hs t w
  unfold F at h
  rw [Fin.comp_cons, Fin.comp_snoc, Fin.cons_snoc_eq_snoc_cons, Fin.cons_snoc_eq_snoc_cons] at h
  let v : Fin (n+2) → H := Fin.cons u (Fin.cons (b i) (b ∘ w))
  have hv : B.symm (b.coord e) :: b i :: (List.ofFn w).map b = List.ofFn v := by
    rw [List.map_ofFn]; unfold v; rw [List.ofFn_cons, List.ofFn_cons]
  have hz : Fin.snoc (α := fun _ : Fin (n+3) => ℕ) (fun _ => 0) 0 = fun _ => 0 := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
  rw [hv, ordinaryCorrelator_eq_complexDescendantCorrelator Y B cor hIn, hz]
  exact h

end HodgeAtoms
