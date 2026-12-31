module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.big_j_coefficient
import all HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.big_j_coefficient
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_bigj_translation
import all HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_bigj_translation
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_nonneg.embedding
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_nonneg.label_shift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.unitarity_reindex
import Mathlib.Tactic

public section
open scoped LaurentPolynomial Classical
namespace HodgeAtoms

/-- The stable negative modes on a finite set of labels, after removing all
input lambda powers. The sign for the last dual insertion remains explicit. -/
theorem centerTwistedBigJ_neg {Γ J H : Type} [Zero Γ] [LinearOrder J] [Fintype J]
    [Ring H] [Algebra ℂ H] [Module ℚ H] (φ : J → H) (deg : J → ℕ)
    (dual : J → H) (e : H[T;T⁻¹])
    (cor : ∀ n : ℕ, Γ → (Fin n → H) → (Fin n → ℕ) → ℂ[T;T⁻¹])
    (U : Finset (J ×ₗ (ℕ ×ₗ ℤ))) (d : Γ) (m : ↥U →₀ ℕ) (q : ℕ) (p : ℤ) :
    let odd := fun u : ↥U => decide (Odd (deg (bulkCls u.1)))
    let numOdd := m.toMultiset.countP (fun u => odd u = true)
    (twistedBigJCoefficient φ deg dual e cor d (m.embDomain (Function.Embedding.subtype _))
      (-(q : ℤ) - 1)).coeff (m.sum (fun u n => (n : ℤ) * bulkLam u.1) + p) =
    if d = 0 ∧ m.degree ≤ 1 then 0 else
    ∑ i, descendantBulkCoefficient odd m fun l =>
      (((-1 : H[T;T⁻¹]) ^ (numOdd * deg i) * (LaurentPolynomial.C (dual i) * e)) *
        AddMonoidAlgebra.map (algebraMap ℂ H).toAddMonoidHom
          (LaurentPolynomial.C ((-1 : ℂ) ^ (l.map fun u => bulkPow u.1).sum) *
            cor (l.length + 1) d (Fin.snoc (fun j => φ (bulkCls (l.get j).1)) (φ i))
              (Fin.snoc (fun j => bulkPow (l.get j).1) q))).coeff p := by
  let ι : ↥U ↪ J ×ₗ (ℕ ×ₗ ℤ) := Function.Embedding.subtype _
  let odd' := fun u : J ×ₗ (ℕ ×ₗ ℤ) => decide (Odd (deg (bulkCls u)))
  let C := fun (i : J) (l : List (J ×ₗ (ℕ ×ₗ ℤ))) =>
    LaurentPolynomial.C ((-1 : ℂ) ^ (l.map bulkPow).sum) *
      cor (l.length + 1) d (Fin.snoc (fun j => φ (bulkCls (l.get j))) (φ i))
        (Fin.snoc (fun j => bulkPow (l.get j)) q)
  let A := fun i => (-1 : H[T;T⁻¹]) ^
    (m.toMultiset.countP (fun u => odd' (ι u) = true) * deg i) *
      (LaurentPolynomial.C (dual i) * e)
  have hd : (m.embDomain ι).degree = m.degree := by
    rw [Finsupp.embDomain_eq_mapDomain, Finsupp.degree_mapDomain]
  have ho : (m.embDomain ι).toMultiset.countP (fun j => odd' j = true) =
      m.toMultiset.countP (fun u => odd' (ι u) = true) := by
    rw [Finsupp.embDomain_eq_mapDomain, toMultiset_countP_mapDomain]
  have expand : twistedBigJCoefficient φ deg dual e cor d (m.embDomain ι) (-(q : ℤ) - 1) =
      if d = 0 ∧ m.degree ≤ 1 then 0 else
      ∑ i, A i * AddMonoidAlgebra.map (algebraMap ℂ H).toAddMonoidHom
        (descendantBulkCoefficient odd' (m.embDomain ι) fun l =>
          C i l * LaurentPolynomial.T (l.map bulkLam).sum) := by
    have hq : ∀ k : ℕ, -(q : ℤ) - 1 ≠ (k : ℤ) := by intro k; omega
    have hq1 : -(q : ℤ) - 1 ≠ 1 := by omega
    have hq0 : ¬ 0 ≤ -(q : ℤ) - 1 := by omega
    have hqq : (-(-(q : ℤ) - 1) - 1).toNat = q := by omega
    simp only [twistedBigJCoefficient, hq1, hq, and_false, ite_false, Finset.sum_const_zero,
      zero_add, hd, hq0, or_false, hqq]
    split
    · rfl
    · refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [A, C]
      rw [← ho, ← mul_assoc]
      congr 1
      apply congrArg (AddMonoidAlgebra.map (algebraMap ℂ H).toAddMonoidHom)
      apply congrArg (descendantBulkCoefficient (R := ℂ[T;T⁻¹]) odd' (m.embDomain ι))
      funext l
      exact mul_right_comm _ _ _
  rw [expand]
  dsimp only
  split
  · rfl
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [descendantBulkCoefficient_embDomain ι (fun _ _ h => h)]
  simp only [List.map_map]
  refine (descendantBulkCoefficient_label_shift (fun j => odd' (ι j)) m (bulkLam ∘ ι)
    (A i) (fun l => C i (l.map ι)) p).trans ?_
  apply congrArg (descendantBulkCoefficient (R := H) (fun j => odd' (ι j)) m)
  funext l
  have hcor (n : ℕ) (g : Fin n → J ×ₗ (ℕ ×ₗ ℤ)) (hn : n = l.length)
      (hg : ∀ j, g j = ι (l.get (Fin.cast hn j))) :
      cor (n + 1) d (Fin.snoc (fun j => φ (bulkCls (g j))) (φ i))
        (Fin.snoc (fun j => bulkPow (g j)) q) =
      cor (l.length + 1) d (Fin.snoc (fun j => φ (bulkCls (l.get j).1)) (φ i))
        (Fin.snoc (fun j => bulkPow (l.get j).1) q) := by
    subst n
    rw [funext hg]
    rfl
  have he := hcor _ (l.map ι).get (List.length_map ..) (by intro j; simp)
  dsimp only [C]
  rw [he, List.map_map]
  rfl

end HodgeAtoms
