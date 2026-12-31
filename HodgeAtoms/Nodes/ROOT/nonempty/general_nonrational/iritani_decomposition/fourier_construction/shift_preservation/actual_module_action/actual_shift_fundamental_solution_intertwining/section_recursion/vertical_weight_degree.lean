module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.vertical_degree
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms

/-- Count signed weights, allowing either of the nonzero weight spaces to be absent. -/
theorem verticalWeightSum {n : ℕ} {Wt : Finset ℤ} (hWt : Wt ⊆ {-1, 1})
    (r : Wt → ℕ) (w : Fin n → ℤ) (hw : ∀ i, w i = 0 ∨ w i ∈ Wt)
    (hc : ∀ a : Wt, Fintype.card {i // w i = a.val} = r a) :
    ∑ i, w i = (if h : 1 ∈ Wt then (r ⟨1, h⟩ : ℤ) else 0) -
      (if h : -1 ∈ Wt then (r ⟨-1, h⟩ : ℤ) else 0) := by
  have count (a : ℤ) (ha : a ≠ 0) :
      (∑ i, if w i = a then (1 : ℤ) else 0) =
        if h : a ∈ Wt then (r ⟨a, h⟩ : ℤ) else 0 := by
    split
    next h =>
      rw [Finset.sum_boole, ← Fintype.card_subtype, ← hc ⟨a,h⟩]
    next h =>
      refine Finset.sum_eq_zero fun i _ => ite_eq_right fun hi => ?_
      exact h (hi ▸ (hw i).resolve_left (hi ▸ ha))
  rw [← count 1 one_ne_zero, ← count (-1) (by decide), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases hw i with h | h
  · simp [h]
  · have hi := hWt h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with h | h <;> norm_num [h]

/-- Compute the degree on the original curve when a line splitting is
given there and its degrees are known in isomorphic coordinates. -/
theorem verticalWeightDegree {K : Type} [Field K] {X Y : Scheme.{0}}
    [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of K))]
    (hdim : topologicalKrullDim X ≤ 1) (e : Y ≅ X)
    (he : e.hom ≫ (X ↘ Spec (.of K)) = Y ↘ Spec (.of K))
    {n : ℕ} (E : FiniteLocallyFreeSheaf.FixedRank X n) (L : Fin n → InvertibleSheaf X)
    (i : E.obj.obj ≅ ⨁ fun j => (L j).obj)
    {Wt : Finset ℤ} (hWt : Wt ⊆ {-1, 1}) (r : Wt → ℕ) (w : Fin n → ℤ)
    (hw : ∀ j, w j = 0 ∨ w j ∈ Wt)
    (hc : ∀ a : Wt, Fintype.card {j // w j = a.val} = r a)
    (k : ℤ) (hd : ∀ j, ((InvertibleSheaf.pullback e.hom).obj (L j)).eulerDegree K = k * w j) :
    ((FiniteLocallyFreeSheaf.determinant X n).obj E).eulerDegree K =
      k * ((if h : 1 ∈ Wt then (r ⟨1, h⟩ : ℤ) else 0) -
        (if h : -1 ∈ Wt then (r ⟨-1, h⟩ : ℤ) else 0)) := by
  rw [eulerDegreeDeterminantOfLines hdim E L i, ← verticalWeightSum hWt r w hw hc,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hd j, ← LineBundleClass.eulerDegree_mk, ← LineBundleClass.eulerDegree_mk,
    ← LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_pullback_of_isIso e.hom he]

end HodgeAtoms
