module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.DirectSum.Module

public section

open scoped BigOperators DirectSum

/-- A finite internal decomposition in each factor gives the corresponding internal decomposition
of the product, indexed by the same finite index type. -/
@[blueprint "hodge_decomposition_components_internal_pi"]
theorem HodgeAtoms.isInternal_pi_submodule
    {R ι κ : Type*} [Semiring R] [Fintype ι] [DecidableEq ι]
    {V : κ → Type*} [∀ a, AddCommMonoid (V a)] [∀ a, Module R (V a)]
    (A : (a : κ) → ι → Submodule R (V a)) (hA : ∀ a, DirectSum.IsInternal (A a)) :
    DirectSum.IsInternal (fun i => Submodule.pi Set.univ (fun a => A a i)) := by
  classical
  let Q := fun i : ι => Submodule.pi Set.univ (fun a => A a i)
  let lift (a : κ) : (∀ pq, Q pq) → (∀ pq, A a pq) :=
    fun z pq => ⟨(z pq).val a, (z pq).property a (Set.mem_univ a)⟩
  have hs (a : κ) : Function.Bijective (fun z : ∀ pq, A a pq =>
      ∑ pq, (z pq : V a)) := by
    let d := DirectSum.linearEquivFunOnFintype R _ (fun pq => A a pq)
    have h : Function.Bijective (DirectSum.coeLinearMap (A a)) := hA a
    convert h.comp d.symm.bijective using 1
    funext z
    rw [Function.comp_apply]
    symm
    calc
      _ = DirectSum.coeLinearMap (A a)
          (∑ pq, DirectSum.of (fun pq => A a pq) pq ((d.symm z) pq)) :=
        congrArg (DirectSum.coeLinearMap (A a)) (DirectSum.sum_univ_of (d.symm z)).symm
      _ = _ := by
        simp only [map_sum, DirectSum.coeLinearMap_of]
        exact Finset.sum_congr rfl fun pq _ => congrArg (fun t => (t pq : V a))
          (d.apply_symm_apply z)
  let d := DirectSum.linearEquivFunOnFintype R _ (fun pq => Q pq)
  have hsum (z : (⨁ pq, Q pq)) (a : κ) :
      DirectSum.coeLinearMap Q z a = ∑ pq, ((lift a (d z)) pq : V a) := by
    calc
      _ = DirectSum.coeLinearMap Q (∑ pq, DirectSum.of (fun pq => Q pq) pq (z pq)) a :=
        congrArg (fun t => DirectSum.coeLinearMap Q t a) (DirectSum.sum_univ_of z).symm
      _ = _ := by
        simp only [map_sum, DirectSum.coeLinearMap_of, Finset.sum_apply]
        rfl
  change Function.Bijective (DirectSum.coeLinearMap Q)
  constructor
  · intro z w he
    apply d.injective
    funext pq
    apply Subtype.ext
    funext a
    have h := congrFun he a
    rw [hsum, hsum] at h
    exact congrArg Subtype.val (congrFun ((hs a).1 h) pq)
  · intro y
    choose z hz using fun a => (hs a).2 (y a)
    let w : ∀ pq, Q pq := fun pq => ⟨fun a => z a pq, fun a _ => (z a pq).property⟩
    refine ⟨d.symm w, ?_⟩
    funext a
    rw [hsum, d.apply_symm_apply]
    exact hz a
