module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Tactic

public section

namespace HodgeAtoms

/-- If an additive equivalence between modules over rings `R` and `S` is semilinear with
respect to a ring isomorphism `R ≃+* S`, then a basis over `S` transports to a basis
over `R`. -/
@[blueprint "basis_of_ringEquiv"]
theorem basis_of_ringEquiv
    {R S : Type*} [CommRing R] [CommRing S] (f : R ≃+* S)
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    {ι : Type*} [Fintype ι]
    (e : M ≃+ N)
    (he : ∀ (r : R) (m : M), e (r • m) = f r • e m)
    (b : Module.Basis ι S N) :
    ∃ b' : Module.Basis ι R M, ∀ i, e (b' i) = b i := by
  classical
  let b' : ι → M := fun i => e.symm (b i)
  have he_apply : ∀ i, e (b' i) = b i := fun i => e.apply_symm_apply (b i)
  have hli : LinearIndependent R b' := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : ∑ i : ι, f (c i) • b i = 0 := by
      have h := congrArg e hc
      simpa only [map_sum, map_zero, he, he_apply] using h
    have hzero := (Fintype.linearIndependent_iff.mp b.linearIndependent) (fun i => f (c i)) hc'
    intro i
    exact f.injective (by simpa using hzero i)
  have hsp : Submodule.span R (Set.range b') = ⊤ := by
    rw [eq_top_iff]
    intro m _
    have hm : e m = ∑ i : ι, b.repr (e m) i • b i := (b.sum_repr (e m)).symm
    let c : ι → R := fun i => f.symm (b.repr (e m) i)
    have hsum : e (∑ i : ι, c i • b' i) = e m := by
      rw [map_sum]
      simp only [he, he_apply]
      rw [hm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [c]
    have hmem : (∑ i : ι, c i • b' i) ∈ Submodule.span R (Set.range b') := by
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have heq : ∑ i : ι, c i • b' i = m := e.injective hsum
    rw [← heq]
    exact hmem
  refine ⟨Module.Basis.mk hli hsp.ge, fun i => ?_⟩
  rw [Module.Basis.mk_apply]
  exact he_apply i

end HodgeAtoms
