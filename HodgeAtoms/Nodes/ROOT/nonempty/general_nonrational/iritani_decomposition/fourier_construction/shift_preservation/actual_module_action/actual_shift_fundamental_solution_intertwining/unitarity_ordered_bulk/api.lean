module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkClass
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkOdd
import all HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module
import all HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkClass
import all HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkDegree
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.Basis.Basic

public section
open AlgebraicGeometry
namespace HodgeAtoms

local notation "Idx" => {n : ℕ // 0 < n}

/-- Realize any word in the finite basis in strictly increasing bulk coordinates.
Slot i uses the i-th power of the equivariant parameter. -/
theorem equivariantBulk_ordered_lift (Y : SmoothProjectiveComplexVariety)
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    {L n : ℕ} (b : Fin (L + 1) → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (d : Fin (L + 1) → ℕ) (w : Fin n → Fin (L + 1)) :
    ∃ a : Fin n → Idx, StrictMono a ∧
      (∀ i, equivariantBulkOdd d (a i) = decide (Odd (d (w i)))) ∧
      ∀ i, equivariantBulkClass Y b (a i) =
        borelLambda (ComplexPoint Y.over) ℂ ^ i.val * b (w i) := by
  let a : Fin n → Idx := fun i => ⟨(w i).val + i.val * (L + 1) + 1, Nat.succ_pos _⟩
  have hidx (i : Fin n) : equivariantBulkIndex L (a i) = (w i, i.val) := by
    unfold equivariantBulkIndex
    apply Prod.ext
    · apply Fin.ext
      simp only [a, Nat.add_sub_cancel, Fin.val_ofNat, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (w i).isLt]
    · simp only [a, Nat.add_sub_cancel, Nat.add_mul_div_right _ _ (Nat.succ_pos L),
        Nat.div_eq_of_lt (w i).isLt, Nat.zero_add]
  refine ⟨a, ?_, ?_, ?_⟩
  · intro i j hij
    have h := Nat.mul_le_mul_right (L + 1) (show i.val.succ ≤ j.val from hij)
    rw [Nat.succ_mul] at h
    change (w i).val + i.val * (L + 1) + 1 < (w j).val + j.val * (L + 1) + 1
    omega
  · intro i
    rw [equivariantBulkOdd_apply]
    unfold equivariantBulkDegree
    rw [hidx]
    have hp : Odd (d (w i) + 2 * i.val) ↔ Odd (d (w i)) := by
      simp only [Nat.odd_iff]
      omega
    simp only [hp]
  · intro i
    unfold equivariantBulkClass
    rw [hidx]

/-- Increasing coordinate tests detect a polynomial-valued multilinear form
on each prescribed tuple of parity subspaces. No symmetry of the form is required. -/
theorem equivariantBulk_multilinear_zero_of_ordered (Y : SmoothProjectiveComplexVariety)
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    {L n : ℕ} (d : Fin (L + 1) → ℕ) (p : Fin n → Bool) :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H :=
      Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (b : Module.Basis (Fin (L + 1)) (Polynomial ℂ) H)
      (T : MultilinearMap (RingHom.id (Polynomial ℂ)) (fun _ : Fin n => H) (Polynomial ℂ)),
      (∀ a : Fin n → Idx, StrictMono a → (∀ i, equivariantBulkOdd d (a i) = p i) →
        T (fun i => equivariantBulkClass Y (fun j => b j) (a i)) = 0) →
      ∀ x : Fin n → H, (∀ i j, b.repr (x i) j ≠ 0 → decide (Odd (d j)) = p i) →
        T x = 0 := by
  classical
  intro H b T ht x hx
  letI : Module (Polynomial ℂ) H :=
    Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  have hb (w : Fin n → Fin (L + 1)) (hw : ∀ i, decide (Odd (d (w i))) = p i) :
      T (fun i => b (w i)) = 0 := by
    obtain ⟨a, ha, hp, he⟩ := equivariantBulk_ordered_lift Y (fun j => b j) d w
    have h := ht a ha (fun i => (hp i).trans (hw i))
    have hl : (fun i => equivariantBulkClass Y (fun j => b j) (a i)) =
        (fun i => (Polynomial.X : Polynomial ℂ) ^ i.val • b (w i)) := by
      funext i
      rw [he i]
      change _ = Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)
        (Polynomial.X ^ i.val) * b (w i)
      rw [map_pow, Polynomial.aeval_X]
    rw [hl, T.map_smul_univ (fun i : Fin n => (Polynomial.X : Polynomial ℂ) ^ i.val)
      (fun i => b (w i))] at h
    simp only [RingHom.id_apply, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left
      (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ Polynomial.X_ne_zero)
  let g := fun (i : Fin n) (j : Fin (L + 1)) => b.repr (x i) j • b j
  have hxsum : x = fun i => ∑ j, g i j := funext fun i => (b.sum_repr (x i)).symm
  rw [hxsum, T.map_sum (α := fun _ => Fin (L + 1)) g]
  refine Finset.sum_eq_zero fun w _ => ?_
  change T (fun i => b.repr (x i) (w i) • b (w i)) = 0
  rw [T.map_smul_univ (fun i => b.repr (x i) (w i)) (fun i => b (w i))]
  simp only [RingHom.id_apply]
  by_cases hn : ∀ i, b.repr (x i) (w i) ≠ 0
  · rw [hb w (fun i => hx i (w i) (hn i)), smul_zero]
  · push Not at hn
    obtain ⟨i, hi⟩ := hn
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, zero_smul]

end HodgeAtoms
