module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Finset.Sort
import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs.cor_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_qde_trr_plug
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_qde_trr_plug_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_qde_trr_sign
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.koszul_reorder

public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- In a fixed TRR splitting the apparent signs depending on the node and test
parities drop out. Thus the contraction can use any basis, including a rational lift. -/
theorem ordinaryCor_TRR_contract (Y : SmoothProjectiveComplexVariety)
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
    {ι : Type} [Fintype ι] (u : Module.Basis ι ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (d₁ d₂ : effectiveNumericalCurveClasses Y.structureMap) (k : ℕ) (i t : Fin N)
    (γ : List (Fin N)) (S : Finset (Fin γ.length))
    (z : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (oz : Bool) (a : ℕ) :
    let L := List.ofFn (γ.get ∘ S.orderEmbOfFin rfl)
    let J := List.ofFn (γ.get ∘ Sᶜ.orderEmbOfFin rfl)
    (∑ e : Fin N, (-1 : ℂ) ^ (a +
        (if oz then (if odd i then 1 else 0) + (if odd t then 1 else 0) +
          γ.countP odd else 0) +
        (if oz then L.countP odd + (if odd e then 1 else 0) else 0) +
        (if odd e then 1 + (if odd i then 1 else 0) +
          (if odd t then 1 else 0) + J.countP odd else 0)) *
      cor d₁ k (L.map b ++ [b e]) z *
      cor d₂ 0 (B.symm (b.coord e) :: b i :: J.map b) (b t)) =
    (-1 : ℂ) ^ a * ∑ e : ι, cor d₁ k (L.map b ++ [u e]) z *
      cor d₂ 0 (B.symm (u.coord e) :: b i :: J.map b) (b t) := by
  classical
  intro L J
  let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  let ins (d : effectiveNumericalCurveClasses Y.structureMap) (j : ℕ)
      (l r : List H) (w : H) : H →ₗ[ℂ] ℂ :=
    { toFun := fun x => cor d j (l ++ x :: r) w
      map_add' := fun x y => by rw [ordinaryCor_add_insert Y B cor hIn]; rfl
      map_smul' := fun c x => by rw [ordinaryCor_smul_insert Y B cor hIn]; rfl }
  have splitCount : ∀ W : Finset (Fin γ.length),
      (List.ofFn (γ.get ∘ W.orderEmbOfFin rfl)).countP odd =
        ∑ p ∈ W, if odd (γ.get p) then 1 else 0 := by
    intro W
    rw [countP_ofFn_eq_sum]
    exact (Finset.sum_image (f := fun p => if odd (γ.get p) then 1 else (0 : ℕ))
      (s := Finset.univ) (W.orderEmbOfFin rfl).injective.injOn).symm.trans
        (congrArg (fun U => ∑ p ∈ U, if odd (γ.get p) then 1 else (0 : ℕ))
          (W.image_orderEmbOfFin_univ rfl))
  have hc : J.countP odd + L.countP odd = γ.countP odd := by
    unfold J L
    rw [splitCount, splitCount, Finset.sum_compl_add_sum,
      ← countP_ofFn_eq_sum odd γ.get, List.ofFn_get]
  let F := ins d₁ k (L.map b) [] z
  let G := ins d₂ 0 [] (b i :: J.map b) (b t)
  refine Eq.trans ?_ (congrArg ((-1 : ℂ) ^ a * ·) (dualBasis_contraction_eq B b u F G))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← mul_assoc]
  by_cases h : cor d₂ 0 (B.symm (b.coord e) :: b i :: J.map b) (b t) = 0
  · have hg : G (B.symm (b.coord e)) = 0 := h
    rw [h, hg, mul_zero, mul_zero]
  have hp : (J.countP odd + (if odd i then 1 else 0) + (if odd e then 1 else 0) +
      (if odd t then 1 else 0)) % 2 = 0 := by
    by_contra hn
    apply h
    have hv := ordinaryCor_hvanish Y b deg odd hodd hb B cor hIn d₂ 0
      (Sum.inl e :: Sum.inr i :: J.map Sum.inr) (Sum.inr t)
    simp only [List.countP_cons, List.countP_map, List.map_cons, List.map_map,
      Sum.elim_inl, Sum.elim_inr, Function.comp_def] at hv
    exact hv ((Nat.mod_two_eq_zero_or_one _).resolve_left hn)
  apply congrArg (· * G (B.symm (b.coord e)))
  apply congrArg (· * F (b e))
  apply bulkQDETRRNegOnePowEqOfModTwo
  cases oz <;> cases he : odd e <;> simp only [he, Bool.false_eq_true, ite_false,
    ite_true] at hp ⊢ <;> omega

end HodgeAtoms
