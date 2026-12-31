module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.weight_pairing

public section
open scoped BigOperators DirectSum TensorProduct Classical
namespace HodgeAtoms

/-- Identification of the full matrix by the signed readings of the standard
columns, independent of any isometry or grading assertion. -/
theorem finiteSlice_regular_matrix
    {A B HT HX HC : Type} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    [AddCommGroup HT] [Module ℂ HT] [AddCommGroup HX] [Module ℂ HX]
    [AddCommGroup HC] [Module ℂ HC]
    {K IX IZ Jc : Type} [Fintype K] [Fintype IX] [Fintype IZ] [Fintype Jc]
    (bT : K → HT) (degT : K → ℕ) (bX : IX → HX) (bZ : IZ → HC)
    (e : A ≃ₐ[ℂ] B) (ι : (IX ⊕ (Jc × IZ)) ≃ K)
    {D M T X Z : Type}
    (a : D → M → ℕ → ℤ → A → ℂ) (b : D → M → ℕ → ℤ → B → ℂ)
    (he : ∀ β ν z k x, b β ν z k (e x) = a β ν z k x)
    (sgn : M → ℤ)
    (rt : T → D → M → ℕ → ℤ → HT)
    (rx : X → D → M → ℕ → ℤ → HX)
    (rz : Z → Jc → D → M → ℕ → ℤ → HC)
    (rel : ℤ → T → X → Z → Prop)
    (Ψ : Module.End A ((IX ⊕ (Jc × IZ)) → A)) (ψ : K → K → B) :
    let L := IX ⊕ (Jc × IZ)
    (∀ inp out : L → A, ∀ w t x c, rel w t x c →
      (∀ β ν z k, rt t β ν z k = sgn ν • ∑ i, a β ν z k (inp i) • bT (ι i)) →
      (∀ β ν z k, rx x β ν z k = sgn ν • ∑ i, a β ν z k (out (.inl i)) • bX i) →
      (∀ j β ν z k, rz c j β ν z k = sgn ν • ∑ i, a β ν z k (out (.inr (j,i))) • bZ i) →
      Ψ inp = out) →
    (∀ l : K, ∃ t x c,
      (∀ β ν z k, rt t β ν z k = sgn ν • ∑ i, b β ν z k (Pi.basisFun B K l i) • bT i) ∧
      (∀ β ν z k, rx x β ν z k = sgn ν • ∑ i, b β ν z k (ψ (ι (.inl i)) l) • bX i) ∧
      (∀ j β ν z k, rz c j β ν z k = sgn ν • ∑ i, b β ν z k (ψ (ι (.inr (j,i))) l) • bZ i) ∧
      rel (degT l) t x c) →
    ∀ i k, ψ (ι i) (ι k) = e (Ψ (Pi.basisFun A _ k) i) := by
  intro L graph read
  intro i l
  obtain ⟨t,x,c,ht,hx,hc,hr⟩ := read (ι l)
  let out (j : L) := e.symm (ψ (ι j) (ι l))
  have hv : ∀ β ν z k j, a β ν z k (out j) = b β ν z k (ψ (ι j) (ι l)) := by
    intro β ν z k j
    rw [← he, show e (out j) = _ from e.apply_symm_apply _]
  have eq : Ψ (Pi.basisFun A L l) = out := by
    refine graph _ out _ t x c hr ?_ ?_ ?_
    · intro β ν z k
      rw [ht, ← Equiv.sum_comp ι (fun i => b β ν z k (Pi.basisFun B K (ι l) i) • bT i)]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [← he]
      simp only [Pi.basisFun_apply, Pi.single_apply, Equiv.apply_eq_iff_eq]
      split <;> simp
    · intro β ν z k
      simpa only [hv] using hx β ν z k
    · intro j β ν z k
      simpa only [hv] using hc j β ν z k
  rw [eq]
  exact (e.apply_symm_apply _).symm

end HodgeAtoms
