module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.connection_coefficients
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.connection_coefficients.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.map_domain
import Mathlib.Algebra.Module.LinearMap.Rat
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs.cor_swap
import Mathlib.Algebra.Algebra.ZMod

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.graded_basis_coordinate
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient_smul
public section
open scoped Classical
open Polynomial
namespace HodgeAtoms

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

theorem ordinary_stage_divisor_product {M : ℕ → Type} [∀ k, AddCommGroup (M k)] [DirectSum.GRing M]
    [Module (Polynomial ℂ) (DirectSum ℕ M)] {D I : Type} [LinearOrder I]
    (Y : SmoothProjectiveComplexVariety) {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)
    (hb : ∀ t, ∃ x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (deg t)),
      b t = DirectSum.of _ (deg t) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (e : Fin N ↪o I) (odd : I → Bool)
    (BW : DirectSum ℕ M ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) (DirectSum ℕ M))
    (res : DirectSum ℕ M →+ OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hsurj : Function.Surjective res) (c : ℂ) (s : ℕ)
    (hP : ∀ x y, B (res x) (res y) = c * (BW x y).coeff s)
    (bulk : I → DirectSum ℕ M) (hbulk : ∀ t, b t = res (bulk (e t)))
    (corW : D → ℕ → List (DirectSum ℕ M) → Module.Dual (Polynomial ℂ) (DirectSum ℕ M))
    (d : D) (ds : effectiveNumericalCurveClasses Y.structureMap)
    (hC : ∀ xs y, cor ds 0 (xs.map res) (res y) = c * (corW d 0 xs y).coeff s)
    (hodd : ∀ u, odd (e u) = decide (deg u % 2 = 1))
    (z : DirectSum ℕ M) (η : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2))
    (hz : res z = DirectSum.of _ 2 η)
    (t : Fin N) (x : DirectSum ℕ M) (hx : ∃ v : M (deg t), x = DirectSum.of M (deg t) v)
    (ht : b t = res x) (m : Fin N →₀ ℕ) :
    let n := TauCeti.oddDegree (fun u => if odd (e u) then (1 : ZMod 2) else 0) m
    res (EquivariantConnection.gradedProductCoefficient BW odd bulk corW
      false z x d (m.mapDomain e)) =
      ∑ i : Fin N, b.repr (res z) i • (((-1 : ℤ) ^ (if odd (e i) then n else 0)) •
        B.symm (descendantBulkCoefficient (fun u => odd (e u)) m (fun w =>
          cor ds 0 (b i :: gradedSign (fun k => Odd k ∧ Odd n) (b t) :: w.map b)))) := by
  intro n
  have hne : x ≠ 0 := by
    intro h
    exact b.ne_zero t (ht.trans (by rw [h, map_zero]))
  let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  let v := gradedSign (fun k => Odd k ∧ Odd n) (b t)
  let G (a : H) (w : List (Fin N)) := cor ds 0 (a :: v :: w.map b)
  let P : H →ₗ[ℂ] H :=
    { toFun := fun a => B.symm (descendantBulkCoefficient (fun u => odd (e u)) m (G a))
      map_add' := by
        intro a a'
        have he : G (a+a') = fun w => G a w + G a' w := by
          funext w
          exact ordinaryCor_add_insert Y B cor hIn ds 0 [] (v :: w.map b) a a'
        rw [he, descendantBulkCoefficient_add, map_add]
      map_smul' := by
        intro r a
        have he : G (r • a) = fun w => r • G a w := by
          funext w
          exact ordinaryCor_smul_insert Y B cor hIn ds 0 [] (v :: w.map b) r a
        rw [he, descendantBulkCoefficient_smul_of_commute, map_smul]
        · rfl
        · intro q y
          rw [eq_ratCast, Rat.cast_smul_eq_qsmul] }
  trans P (res z)
  swap
  · conv_lhs => rw [← b.sum_repr (res z), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    by_cases h : deg i = 2
    · rw [hodd, h]
      simp only [show decide (2 % 2 = 1) = false by decide, Bool.false_eq_true,
        ite_false, pow_zero, one_smul]
      rfl
    · have hi : b.repr (res z) i = 0 := by
        rw [hz]
        exact gradedBasis_repr_of_ne b deg hb 2 η i h
      rw [hi,zero_smul,zero_smul]
  suffices h : res (EquivariantConnection.gradedProductCoefficient BW odd bulk corW
      false z x d (m.mapDomain e)) = ((-1 : ℤ) ^ (if false then n else 0)) • P (res z) by
    simpa using h
  refine gradedProductCoefficient_stage e odd m BW B res hsurj c s hP bulk corW d
    false z x (deg t) hx hne (G (res z)) ?_
  intro w y
  have he : (z :: x :: (w.map e).map bulk).map res = res z :: b t :: w.map b := by
    have hmap : res ∘ bulk ∘ e = ⇑b := funext fun u => (hbulk u).symm
    simp only [List.map_cons, List.map_map, hmap, ← ht]
  have hcorr := hC (z :: x :: (w.map e).map bulk) y
  rw [he] at hcorr
  dsimp only [G,v]
  rw [gradedSign_basis Y b deg hb]
  have hscale (r : ℂ) :
      cor ds 0 (res z :: (r • b t) :: w.map b) = r • cor ds 0 (res z :: b t :: w.map b) :=
    ordinaryCor_smul_insert Y B cor hIn ds 0 [res z] (w.map b) r (b t)
  rw [hscale, LinearMap.smul_apply, hcorr]
  by_cases h : Odd (deg t) ∧ Odd n
  · simp only [n] at h ⊢
    simp [h]
  · simp only [n] at h ⊢
    simp [h]

end HodgeAtoms
