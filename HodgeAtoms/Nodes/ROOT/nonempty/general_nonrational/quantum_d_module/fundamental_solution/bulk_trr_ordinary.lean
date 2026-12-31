module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_qde_trr_plug
import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs.cor_complex
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs

import TauCeti.Data.Fin.Tuple.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_trr_rotate

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_trr_change_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_trr_contract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_trr_primary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_trr_first
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_trr_sym
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_qde_trr_sign
public import Mathlib.Algebra.Order.Antidiag.Prod

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.koszul_reorder
public section
open AlgebraicGeometry CategoryTheory
namespace HodgeAtoms
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- Ordinary topological recursion at the final test marking from simultaneous adjacent transpositions. -/
theorem ordinaryCor_hTRR_of_adjacent (Y : SmoothProjectiveComplexVariety)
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
    [Finset.HasAntidiagonal (effectiveNumericalCurveClasses Y.structureMap)]
    (hswap : ∀ (d : effectiveNumericalCurveClasses Y.structureMap) (n : ℕ) (a b : Fin n), b.val = a.val + 1 →
      ∀ (p ds : Fin n → ℕ) (v : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ),
        (∀ i, ∃ z, v i = DirectSum.of _ (ds i) z) →
        complexDescendantCorrelator Y n p d v =
          (if Odd (ds a) ∧ Odd (ds b) then (-1 : ℂ) else 1) *
            complexDescendantCorrelator Y n (p ∘ Equiv.swap a b) d (v ∘ Equiv.swap a b))
    (d : effectiveNumericalCurveClasses Y.structureMap) (k : ℕ) (i t : Fin N) (γ : List (Fin N)) (z : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (oz : Bool) :
      cor d (k + 1) (b t :: b i :: γ.map (⇑b)) z =
        ∑ dg ∈ Finset.antidiagonal d, ∑ S : Finset (Fin γ.length), ∑ e : Fin N,
          ((-1 : ℂ) ^ ((∑ p ∈ S, deg (γ.get p) * (deg i + deg t +
              ∑ q ∈ Sᶜ.filter (· < p), deg (γ.get q))) +
            (if odd i = true ∧ odd t = true then 1 else 0) +
            (if odd t = true then
              (List.ofFn (γ.get ∘ (Sᶜ.orderEmbOfFin rfl))).countP odd else 0) +
            (if oz = true then (if odd i = true then 1 else 0) +
              (if odd t = true then 1 else 0) + γ.countP odd else 0) +
            (if oz = true then
              (List.ofFn (γ.get ∘ (S.orderEmbOfFin rfl))).countP odd +
                (if odd e = true then 1 else 0) else 0) +
            (if odd e = true then 1 + (if odd i = true then 1 else 0) +
              (if odd t = true then 1 else 0) +
              (List.ofFn (γ.get ∘ (Sᶜ.orderEmbOfFin rfl))).countP odd else 0))) *
          cor dg.1 k (((List.ofFn (γ.get ∘ (S.orderEmbOfFin rfl))).map (⇑b)) ++
            [b e]) z *
          cor dg.2 0 (B.symm (b.coord e) :: b i ::
            (List.ofFn (γ.get ∘ (Sᶜ.orderEmbOfFin rfl))).map (⇑b)) (b t) := by
  classical
  have hz : z ∈ Submodule.span ℂ (Set.range b) := by
    rw [b.span_eq]; exact Submodule.mem_top
  induction hz using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, mul_add, add_mul, Finset.sum_add_distrib, hx, hy]
  | smul a x _ hx =>
    simp only [map_smul, smul_eq_mul, hx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun dg _ => Finset.sum_congr rfl fun S _ =>
      Finset.sum_congr rfl fun e _ => ?_
    ac_rfl
  | mem z hz =>
    obtain ⟨s,rfl⟩ := hz
    have first := fun (ν : effectiveNumericalCurveClasses Y.structureMap) (l n : ℕ)
        (w : Fin n → Fin N) =>
      ordinaryCor_first_of_adjacent Y b deg odd hodd B cor hIn ν l n s w
        (fun a c h p x => hswap ν _ a c h p (deg ∘ x) (b ∘ x) (fun j => hb (x j)))
    have sw := ordinaryCor_hsymList_of_adjacent Y b deg odd hodd hb B cor hIn d
      (hswap d) (k+1) [] (Sum.inr t) (Sum.inr i) (γ.map Sum.inr)
    simp only [List.nil_append, List.map_cons, List.map_map, Sum.elim_inr, Function.comp_def,
      (show odd t = true ∧ odd i = true ↔ odd i = true ∧ odd t = true from and_comm)] at sw
    have hl := first d (k+1) (γ.length+2) (Fin.cons i (Fin.cons t γ.get))
    rw [Fin.comp_cons, Fin.comp_cons, List.ofFn_cons, List.ofFn_cons, List.ofFn_get,
      List.countP_cons, List.countP_cons, List.map_cons, List.map_cons] at hl
    have zeroCons (n : ℕ) :
        Fin.cons (α := fun _ : Fin (n+1) => ℕ) 0 (fun _ => 0) = fun _ => 0 := by
      funext j
      refine Fin.cases ?_ (fun _ => ?_) j <;> simp
    have hb' := hb
    choose v hv using hb'
    have hr := genusZeroTRR_complex_basis Y B cor hIn b d γ.length k 0 0 (fun _ => 0)
      (deg s) (deg i) (deg t) (deg ∘ γ.get) (v s) (v i) (v t) (fun j => v (γ.get j))
    simp only [Function.comp_apply, ← hv, zeroCons] at hr
    have hl' := hl.symm.trans hr
    rw [sw, LinearMap.smul_apply, smul_eq_mul]
    let u := if odd s then γ.countP odd + (if odd t then 1 else 0) +
      (if odd i then 1 else 0) else 0
    have hu : (-1 : ℂ) ^ u * (-1 : ℂ) ^ u = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; simp
    have hins (x : ℂ) : x = (-1 : ℂ) ^ u * ((-1 : ℂ) ^ u * x) := by
      rw [← mul_assoc, hu, one_mul]
    rw [hins (cor d (k+1) _ (b s)), hl']
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun dg _ => Finset.sum_congr rfl fun S _ => ?_
    let L := γ.get ∘ S.orderEmbOfFin rfl
    let J := γ.get ∘ Sᶜ.orderEmbOfFin rfl
    let A := (∑ p ∈ S, deg (γ.get p) * (deg i + deg t +
        ∑ q ∈ Sᶜ.filter (· < p), deg (γ.get q))) +
      (if odd i ∧ odd t then 1 else 0) +
      (if odd t then (List.ofFn J).countP odd else 0)
    refine Eq.trans ?_ (ordinaryCor_TRR_contract Y b deg odd hodd hb B cor hIn b
      dg.1 dg.2 k i t γ S (b s) oz A).symm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hf := first dg.1 k (S.card+1) (Fin.snoc L e)
    rw [Fin.comp_snoc, Fin.cons_snoc_eq_snoc_cons, List.ofFn_succ',
      List.concat_eq_append] at hf
    simp only [Fin.snoc_castSucc, Fin.snoc_last, List.map_append, List.map_singleton,
      List.countP_append, List.countP_cons, List.countP_nil, zero_add] at hf
    have hp := ordinaryCor_primary_trr_of_adjacent Y b deg odd hodd hb B cor hIn dg.2
      (hswap dg.2) _ J e i t
    have hz' : Fin.snoc (α := fun _ : Fin (S.card+2) => ℕ) (Fin.cons k (fun _ => 0)) 0 =
        Fin.cons k (fun _ => 0) := by
      rw [← Fin.cons_snoc_eq_snoc_cons]
      congr 1
      funext j
      refine Fin.lastCases ?_ (fun _ => ?_) j <;> simp
    rw [hz']
    simp only [L, J, Function.comp_def] at hf hp
    rw [hf, hp]
    by_cases h : cor dg.2 0 (B.symm (b.coord e) :: b i :: (List.ofFn J).map b) (b t) = 0
    · simp only [J, Function.comp_def] at h ⊢
      simp only [h, mul_zero]
    have hvn := ordinaryCor_hvanish Y b deg odd hodd hb B cor hIn dg.2 0
      (Sum.inl e :: Sum.inr i :: (List.ofFn J).map Sum.inr) (Sum.inr t)
    simp only [List.countP_cons, List.countP_map, List.map_cons, List.map_map,
      Sum.elim_inl, Sum.elim_inr, Function.comp_def] at hvn
    have heven : ((List.ofFn J).countP odd + (if odd i then 1 else 0) +
        (if odd e then 1 else 0) + (if odd t then 1 else 0)) % 2 = 0 :=
      (Nat.mod_two_eq_zero_or_one _).resolve_right (mt hvn h)
    have splitCount : ∀ W : Finset (Fin γ.length),
        (List.ofFn (γ.get ∘ W.orderEmbOfFin rfl)).countP odd =
          ∑ p ∈ W, if odd (γ.get p) then 1 else 0 := by
      intro W
      rw [countP_ofFn_eq_sum]
      exact (Finset.sum_image (f := fun p => if odd (γ.get p) then 1 else (0 : ℕ))
        (s := Finset.univ) (W.orderEmbOfFin rfl).injective.injOn).symm.trans
          (congrArg (fun U => ∑ p ∈ U, if odd (γ.get p) then 1 else (0 : ℕ))
            (W.image_orderEmbOfFin_univ rfl))
    have hc : (List.ofFn J).countP odd + (List.ofFn L).countP odd = γ.countP odd := by
      unfold J L
      rw [splitCount, splitCount, Finset.sum_compl_add_sum,
        ← countP_ofFn_eq_sum odd γ.get, List.ofFn_get]
    have hu' : (-1 : ℂ) ^ u *
        (-1 : ℂ) ^ (if odd s then (List.ofFn L).countP odd + (if odd e then 1 else 0)
          else 0) = 1 := by
      rw [← pow_add, ← pow_zero (-1 : ℂ)]
      apply bulkQDETRRNegOnePowEqOfModTwo
      unfold u
      rw [← hc]
      cases odd s <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
    unfold A
    conv_rhs => rw [pow_add, pow_add]
    have hins' (x : ℂ) : x = ((-1 : ℂ) ^ u *
        (-1 : ℂ) ^ (if odd s then (List.ofFn L).countP odd + (if odd e then 1 else 0)
          else 0)) * x := by rw [hu', one_mul]
    refine Eq.trans ?_ (hins' _).symm
    simp only [L, J, Function.comp_def]
    ac_rfl

end HodgeAtoms
