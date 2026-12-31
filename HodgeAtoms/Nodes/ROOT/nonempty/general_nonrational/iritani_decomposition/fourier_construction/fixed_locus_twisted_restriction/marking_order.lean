module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.suffix_initial
public section
namespace HodgeAtoms
/-- Extend arm operators to the original marking order. The extension
preserves the given submonoid and recovers every signed block exactly. -/
theorem bigJFixed_marking_order {R : Type*} [Ring R] {m s h : ℕ}
    (ι₀ : Fin (m+1) ↪ Fin s) (σ : Fin h → Fin s) :
    let slots := fun i => Finset.univ.filter fun a => σ a = i
    let ord := fun i => (slots i).orderEmbOfFin rfl
    let n := fun j => (slots (ι₀ j)).card
    let free := (Finset.univ.map ι₀)ᶜ
    ∀ (f : ∀ i, Fin (n i+1) → R) (x : Fin (m+1) → Rˣ),
    ∃ (units : Fin s → Rˣ) (mark : Fin h → R),
    (∀ i, units (ι₀ i) = x i) ∧
    (∀ i j, mark (ord (ι₀ i) j) = f i j.castSucc) ∧
    ∀ (t : Fin s → ℕ) (k : Fin h → ℕ),
    let b₀ := fun i => (-1 : R) ^ (t (ι₀ i)+1) * (↑(units (ι₀ i) ^ (-(t (ι₀ i) : ℤ) - 1)) : R)
    let left := fun i => b₀ i * (List.ofFn fun r : Fin (n i) =>
      mark (ord (ι₀ i) r) ^ k (ord (ι₀ i) r)).reverse.prod
    left = (fun i => (-1 : R) ^ (t (ι₀ i)+1) * (↑(x i ^ (-(t (ι₀ i) : ℤ) - 1)) : R) *
      (List.ofFn fun r : Fin (n i) => f i r.castSucc ^ k (ord (ι₀ i) r)).reverse.prod) ∧
    ∀ A : Submonoid R, (∀ i j, f i j ∈ A) →
      (∀ i, (-1 : R) ^ (t (ι₀ i)+1) * (↑(x i ^ (-(t (ι₀ i) : ℤ) - 1)) : R) ∈ A) →
      (∀ a, (if σ a ∈ free then (1 : R) else mark a ^ k a) ∈ A) ∧ (∀ i, b₀ i ∈ A) := by
  classical
  intro slots ord n free f x
  let units := Function.extend ι₀ x (fun _ => 1)
  have hu (i) : units (ι₀ i) = x i := ι₀.injective.extend_apply _ _ i
  let ind := fun z : Σ i, Fin (n i) => ord (ι₀ z.1) z.2
  have hi : Function.Injective ind := by
    rintro ⟨i,a⟩ ⟨j,b⟩ eq
    have hh (i) (a : Fin (n i)) : σ (ind ⟨i,a⟩) = ι₀ i :=
      (Finset.mem_filter.mp ((slots (ι₀ i)).orderEmbOfFin_mem rfl a)).2
    have ij := ι₀.injective ((hh i a).symm.trans ((congrArg σ eq).trans (hh j b)))
    subst j
    exact congrArg (Sigma.mk i) ((ord (ι₀ i)).injective eq)
  let mark := Function.extend ind (fun z => f z.1 z.2.castSucc) (fun _ => 1)
  have hm (i) (a : Fin (n i)) : mark (ord (ι₀ i) a) = f i a.castSucc :=
    hi.extend_apply _ _ ⟨i,a⟩
  refine ⟨units,mark,hu,hm,?_⟩
  intro t k b₀ left
  refine ⟨by simp only [left,b₀,hu,hm],?_⟩
  intro A hf hx
  constructor
  · intro a
    split
    · exact A.one_mem
    refine A.pow_mem ?_ _
    by_cases h : a ∈ Set.range ind
    · obtain ⟨⟨i,j⟩,rfl⟩ := h
      change mark (ord (ι₀ i) j) ∈ A
      rw [hm]
      exact hf i _
    rw [show mark a = 1 from Function.extend_apply' _ _ _ h]
    exact A.one_mem
  · intro i
    unfold b₀
    rw [hu]
    exact hx i
end HodgeAtoms
