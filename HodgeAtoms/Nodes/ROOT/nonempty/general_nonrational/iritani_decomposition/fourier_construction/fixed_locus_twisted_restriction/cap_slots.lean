module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.sort_fibres
public section
namespace HodgeAtoms
open scoped Classical

/-- The ordered tuple test at the empty suffix uses the arm polynomial in
each occupied slot, the singleton input in every other slot, and the output last. -/
theorem bigJFixed_cap_slots {R : Type} [Monoid R] {n m h : ℕ}
    (u : Fin n ↪ Fin m) (σ : Fin h → Fin m) (c : Fin h → R) (z : R)
    (arm : Fin n → R) (free : Fin (m+1) → R) :
    let L := fun i => Finset.univ.filter fun a => σ a = i
    let block := fun i => (List.ofFn fun j : Fin (L i).card => c ((L i).orderEmbOfFin rfl j)).prod
    (∀ i, i ∉ Set.range u → (L i).card = 1) →
    (∀ a, σ a ∉ Set.range u → free (σ a).castSucc = c a) →
    free (Fin.last m) = z →
    (∀ j, arm j = block (u j)) →
    let U := u.trans Fin.castSuccEmb
    (List.ofFn (Function.extend U arm free)).prod = (List.ofFn block).prod * z := by
  intro L block card hf hz ha U
  have last : Function.extend U arm free (Fin.last m) = z := by
    rw [Function.extend_apply',hz]
    rintro ⟨j,hj⟩
    exact Fin.castSucc_ne_last (u j) hj
  have hh (i : Fin m) : Function.extend U arm free i.castSucc = block i := by
    by_cases hi : i ∈ Set.range u
    · obtain ⟨j,rfl⟩ := hi
      exact (U.injective.extend_apply arm free j).trans (ha j)
    rw [Function.extend_apply' (f := U) _ _ _ (fun ⟨j,hj⟩ => hi ⟨j,Fin.castSucc_injective _ hj⟩)]
    have h : ∀ j : Fin (L i).card, c ((L i).orderEmbOfFin rfl j) = free i.castSucc := by
      intro j
      have e := (Finset.mem_filter.mp ((L i).orderEmbOfFin_mem rfl j)).2
      exact (hf _ (by rw [e]; exact hi)).symm.trans (by rw [e])
    unfold block
    simp only [h,List.ofFn_const,List.prod_replicate,card i hi,pow_one]
  rw [List.ofFn_succ',List.concat_eq_append,List.prod_append,List.prod_singleton,last]
  exact congrArg (· * z) (congrArg List.prod (congrArg List.ofFn (funext hh)))
end HodgeAtoms
