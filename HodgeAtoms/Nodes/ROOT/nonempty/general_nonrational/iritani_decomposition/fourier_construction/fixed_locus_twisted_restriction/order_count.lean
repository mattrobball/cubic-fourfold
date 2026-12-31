module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.Group.End

public section
namespace HodgeAtoms
open Finset
open scoped Classical
variable {m n s : ℕ} {D : Type} [Zero D]

/-- Extend a permutation of arms by fixing the unused slots. Restricting a
stabilizer of the marking and degree data to the arms is the inverse. -/
theorem bigJFixed_order_equiv (σ : Fin m → Fin s) (d : Fin s → D) (u : Fin n ↪ Fin s)
    (free : ∀ i, i ∉ Set.range u ↔ #{a | σ a = i} = 1 ∧ d i = 0) :
    ∃ e : {π : Equiv.Perm (Fin n) // (∀ a j, σ a = u j → π j = j) ∧
        (∀ j, d (u (π j)) = d (u j))} ≃
      {τ : Equiv.Perm (Fin s) // τ ∘ σ = σ ∧ d ∘ τ.symm = d},
      (∀ π j, (e π).val (u j) = u (π.val j)) ∧
      (∀ π i, i ∉ Set.range u → (e π).val i = i) ∧
      ∀ τ j, u ((e.symm τ).val j) = τ.val (u j) := by
  let P := fun π : Equiv.Perm (Fin n) =>
    (∀ a j, σ a = u j → π j = j) ∧ (∀ j, d (u (π j)) = d (u j))
  let Q := fun τ : Equiv.Perm (Fin s) => τ ∘ σ = σ ∧ d ∘ τ.symm = d
  let v := Equiv.ofInjective u u.injective
  let E := fun π : Equiv.Perm (Fin n) => π.extendDomain v
  have onU (π) (j) : E π (u j) = u (π j) := Equiv.Perm.extendDomain_apply_image π v j
  have off (π) (i) (hi : i ∉ Set.range u) : E π i = i :=
    Equiv.Perm.extendDomain_apply_not_subtype π v hi
  have valid (π) (h : P π) : Q (E π) := by
    constructor
    · funext a
      change E π (σ a) = σ a
      by_cases ha : σ a ∈ Set.range u
      · obtain ⟨j, hj⟩ := ha
        rw [← hj, onU, h.1 a j hj.symm]
      · exact off π _ ha
    · have hd (i) : d (E π i) = d i := by
        by_cases hi : i ∈ Set.range u
        · obtain ⟨j, rfl⟩ := hi
          rw [onU, h.2]
        · rw [off π i hi]
      funext i
      exact (hd ((E π).symm i)).symm.trans (congrArg d ((E π).apply_symm_apply i))
  let extend : Subtype P → Subtype Q := fun π => ⟨E π.val, valid _ π.property⟩
  have bij : Function.Bijective extend := by
    constructor
    · intro π κ h
      apply Subtype.ext
      apply Equiv.ext; intro j
      apply u.injective
      rw [← onU, ← onU]
      exact congrArg (fun τ : Subtype Q => τ.val (u j)) h
    · rintro ⟨τ, hτ⟩
      have fixed (i) (hi : i ∉ Set.range u) : τ i = i := by
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp ((free i).mp hi).1
        have he := (mem_filter.mp (ha.symm ▸ mem_singleton_self a :
          a ∈ univ.filter fun a => σ a = i)).2
        rw [← he]
        exact congrFun hτ.1 a
      have stable (i) : τ i ∈ Set.range u ↔ i ∈ Set.range u := by
        constructor
        · intro h
          by_contra hn
          exact hn ((fixed i hn) ▸ h)
        · intro h
          by_contra hn
          have he : τ i = i := τ.injective (fixed (τ i) hn)
          exact hn (he.symm ▸ h)
      let π := v.trans ((τ.subtypePerm stable).trans v.symm)
      have comm (j) : u (π j) = τ (u j) := congrArg Subtype.val
        (v.apply_symm_apply ((τ.subtypePerm stable) (v j)))
      have hp : P π := by
        constructor
        · intro a j hj
          apply u.injective
          rw [comm, ← hj]
          exact congrFun hτ.1 a
        · intro j
          rw [comm]
          exact (congrFun hτ.2 (τ (u j))).symm.trans (congrArg d (τ.symm_apply_apply _))
      refine ⟨⟨π, hp⟩, Subtype.ext ?_⟩
      change E π = τ
      apply Equiv.ext; intro i
      by_cases hi : i ∈ Set.range u
      · obtain ⟨j,rfl⟩ := hi
        rw [onU, comm]
      · exact (off π i hi).trans (fixed i hi).symm
  let e := Equiv.ofBijective extend bij
  refine ⟨e, fun π j => onU _ _, fun π i hi => off _ _ hi, fun τ j => ?_⟩
  exact (onU (e.symm τ).val j).symm.trans
    (congrArg (fun a : Subtype Q => a.val (u j)) (e.apply_symm_apply τ))

/-- A permutation fixing every marked arm preserves the ordered list of its labels. -/
theorem bigJFixed_order_labels (σ : Fin m → Fin s) (u : Fin n ↪ Fin s)
    (π : Equiv.Perm (Fin n)) (fix : ∀ a j, σ a = u j → π j = j) (a : Fin n) :
    let L := fun i => univ.filter fun j => σ j = i
    let k := fun i => (L (u i)).card
    ∃ h : k (π a) = k a, ∀ b : Fin (k a),
      (L (u (π a))).orderEmbOfFin rfl (Fin.cast h.symm b) =
      (L (u a)).orderEmbOfFin rfl b := by
  intro L k
  have he : L (u (π a)) = L (u a) := by
    ext j
    simp only [L, mem_filter, mem_univ, true_and]
    constructor
    · intro h
      exact h.trans (congrArg u (π.injective (fix _ _ h)))
    · intro h
      rwa [fix _ _ h]
  have aux (A B : Finset (Fin m)) (h : A = B) :
      ∃ e : A.card = B.card, ∀ b : Fin B.card,
        A.orderEmbOfFin rfl (Fin.cast e.symm b) = B.orderEmbOfFin rfl b := by
    subst B
    exact ⟨rfl, fun _ => rfl⟩
  exact aux _ _ he

/-- Count ordered tuples by extending the admissible arm permutations to all slots. -/
theorem bigJFixed_order_count (σ : Fin m → Fin s) (d : Fin s → D) (u : Fin n ↪ Fin s)
    (free : ∀ i, i ∉ Set.range u ↔ #{a | σ a = i} = 1 ∧ d i = 0)
    (T : Type) [Fintype T] (ok : T → Equiv.Perm (Fin n) → Prop)
    (exists_iff : ∀ π, (∃ t, ok t π) ↔ (∀ a j, σ a = u j → π j = j) ∧
      (∀ j, d (u (π j)) = d (u j)))
    (unique : ∀ π t t', ok t π → ok t' π → t = t') :
    Fintype.card (Σ t, {π // ok t π}) =
      #{τ : Equiv.Perm (Fin s) | τ ∘ σ = σ ∧ d ∘ τ.symm = d} := by
  obtain ⟨e, -⟩ := bigJFixed_order_equiv σ d u free
  let P := fun π : Equiv.Perm (Fin n) =>
    (∀ a j, σ a = u j → π j = j) ∧ (∀ j, d (u (π j)) = d (u j))
  let f : (Σ t, {π // ok t π}) → Subtype P :=
    fun x => ⟨x.2.val, (exists_iff _).mp ⟨x.1, x.2.property⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨t, π, h⟩ ⟨t', π', h'⟩ he
      have he' : π = π' := congrArg Subtype.val he
      subst π'
      have ht := unique π t t' h h'
      subst t'
      rfl
    · rintro ⟨π,hπ⟩
      obtain ⟨t, ht⟩ := (exists_iff π).mpr hπ
      exact ⟨⟨t, π, ht⟩, rfl⟩
  exact (Fintype.card_congr ((Equiv.ofBijective f hf).trans e)).trans (Fintype.card_subtype _)

end HodgeAtoms
