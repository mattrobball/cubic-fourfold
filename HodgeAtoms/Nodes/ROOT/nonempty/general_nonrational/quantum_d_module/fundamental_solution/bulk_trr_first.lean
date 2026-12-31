module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_trr_rotate
import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs.cor_complex
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs

public section
open AlgebraicGeometry CategoryTheory
namespace HodgeAtoms
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- For a homogeneous basis the first descendant can be evaluated using the
ordinary solution inputs after rotating the distinguished marking to the end. -/
theorem ordinaryCor_first_of_adjacent (Y : SmoothProjectiveComplexVariety) {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (odd : Fin N → Bool)
    (hodd : ∀ t, odd t = decide (deg t % 2 = 1))
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (d : effectiveNumericalCurveClasses Y.structureMap)
    (k n : ℕ) (z : Fin N) (w : Fin n → Fin N)
    (hswap : ∀ (a c : Fin (n+1)), c.val = a.val + 1 →
      ∀ (p : Fin (n+1) → ℕ) (x : Fin (n+1) → Fin N),
        complexDescendantCorrelator Y (n+1) p d (b ∘ x) =
          (if Odd (deg (x a)) ∧ Odd (deg (x c)) then (-1 : ℂ) else 1) *
            complexDescendantCorrelator Y (n+1) (p ∘ Equiv.swap a c) d
              (b ∘ (x ∘ Equiv.swap a c))) :
    complexDescendantCorrelator Y (n+1) (Fin.cons k (fun _ => 0)) d
        (Fin.cons (b z) (b ∘ w)) =
      (-1 : ℂ) ^ (if odd z then (List.ofFn w).countP odd else 0) *
        cor d k ((List.ofFn w).map b) (b z) := by
  let I := Fin N × ℕ
  let F (v : Fin (n+1) → I) :=
    complexDescendantCorrelator Y (n+1) (Prod.snd ∘ v) d (b ∘ (Prod.fst ∘ v))
  let o : I → Bool := odd ∘ Prod.fst
  have hs : ∀ (v : Fin (n+1) → I) (a c : Fin (n+1)), c.val = a.val + 1 →
      F v = (if o (v a) ∧ o (v c) then (-1 : ℂ) else 1) * F (v ∘ Equiv.swap a c) := by
    intro v a c hac
    have ho (j : Fin N) : Odd (deg j) ↔ odd j = true := by
      rw [hodd, decide_eq_true_eq, Nat.odd_iff]
    simpa only [ho, Function.comp_apply, o, F, Function.comp_assoc] using
      hswap a c hac (Prod.snd ∘ v) (Prod.fst ∘ v)
  let f : Fin N → I := fun i => (i,0)
  have h := bulkTRR_rotate_of_adjacent o n F hs (z,k) (f ∘ w)
  unfold F at h
  rw [Fin.comp_cons, Fin.comp_cons, Fin.comp_cons, Fin.comp_snoc, Fin.comp_snoc,
    Fin.comp_snoc, ← List.map_ofFn, List.countP_map] at h
  rw [List.map_ofFn, ordinaryCorrelator_eq_complexDescendantCorrelator Y B cor hIn]
  exact h

end HodgeAtoms
