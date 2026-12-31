module

public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient
public import HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex
import all HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient
import all HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex
import HodgeAtoms.Nodes.change.virtual_borel_pushforward_degree

public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory HodgeAtoms.Stack
open scoped BigOperators

namespace HodgeAtoms

/-- The virtual dimension of a restricted stage is the one of the class it is restricted to. -/
theorem FiniteBorelDescendantStage.reindex_v {C C' : Type*} {n a b : ℕ} {Y B : TopCat}
    (D : FiniteBorelDescendantStage C n a b Y B) (f : C' → C) (c : C') :
    (D.reindex f).v c = D.v (f c) := by
  rfl

/-- The components of a degreewise linear map. -/
theorem directSum_toModule_lof_comp_apply {A B : ℕ → Type} [∀ j, AddCommGroup (A j)]
    [∀ j, Module ℂ (A j)] [∀ j, AddCommGroup (B j)] [∀ j, Module ℂ (B j)]
    (f : ∀ j, A j →ₗ[ℂ] B j) (x : DirectSum ℕ A) (e : ℕ) :
    DirectSum.toModule ℂ ℕ (DirectSum ℕ B) (fun j => (DirectSum.lof ℂ ℕ B j).comp (f j)) x e =
      f e (x e) := by
  classical
  refine DirectSum.induction_on x ?_ (fun i y => ?_) (fun y z hy hz => ?_)
  · rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
  · rw [← DirectSum.lof_eq_of ℂ, DirectSum.toModule_lof, LinearMap.comp_apply,
      DirectSum.lof_eq_of, DirectSum.lof_eq_of]
    by_cases h : e = i
    · subst h
      rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ h, DirectSum.of_eq_of_ne _ _ _ h, map_zero]
  · rw [map_add, DirectSum.add_apply, DirectSum.add_apply, map_add, hy, hz]

/-- A nonzero component of a product comes from nonzero components of the two factors. -/
private theorem mul_component_ne_zero_exists {A : ℕ → Type*} [∀ i, AddCommMonoid (A i)]
    [DirectSum.GSemiring A] (x y : DirectSum ℕ A) (J : ℕ) (h : (x * y) J ≠ 0) :
    ∃ i j, x i ≠ 0 ∧ y j ≠ 0 ∧ J = i + j := by
  classical
  by_contra hcon
  apply h
  rw [DirectSum.mul_eq_sum_support_ghas_mul, DirectSum.sum_apply]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.mem_product, DFinsupp.mem_support_iff, DFinsupp.mem_support_iff] at hp
  exact DirectSum.of_eq_of_ne _ _ _ fun hJ => hcon ⟨p.1, p.2, hp.1, hp.2, hJ⟩

/-- A nonzero component of a product of finitely many classes comes from nonzero components of the
factors. -/
private theorem prod_ofFn_component_ne_zero_exists {A : ℕ → Type*} [∀ i, AddCommMonoid (A i)]
    [DirectSum.GSemiring A] {n : ℕ} (x : Fin n → DirectSum ℕ A) (J : ℕ)
    (h : (List.ofFn x).prod J ≠ 0) :
    ∃ e : Fin n → ℕ, (∀ i, x i (e i) ≠ 0) ∧ J = ∑ i, e i := by
  classical
  induction n generalizing J with
  | zero =>
    refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
    rw [Fin.sum_univ_zero]
    by_contra hJ
    apply h
    rw [List.ofFn_zero, List.prod_nil, DirectSum.one_def]
    exact DirectSum.of_eq_of_ne _ _ _ hJ
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons] at h
    obtain ⟨i, j, hi, hj, hJ⟩ := mul_component_ne_zero_exists _ _ J h
    obtain ⟨e, he, hsum⟩ := ih (fun k => x k.succ) j hj
    refine ⟨Fin.cons i e, fun a => ?_, ?_⟩
    · refine Fin.cases ?_ (fun k => ?_) a
      · rw [Fin.cons_zero]
        exact hi
      · rw [Fin.cons_succ]
        exact he k
    · rw [Fin.sum_univ_succ, hJ, hsum]
      simp only [Fin.cons_zero, Fin.cons_succ]

/-- Applying operators which lower the degree by one along a list lowers the degree by its
length. -/
private theorem foldl_sigma_fst {A : ℤ → Type*} {ι : Type*} (f : ι → ∀ t : ℤ, A t → A (t - 1))
    (l : List ι) (z : Σ t, A t) :
    (l.foldl (fun (y : Σ t, A t) i => (⟨y.1 - 1, f i y.1 y.2⟩ : Σ t, A t)) z).1 =
      z.1 - l.length := by
  induction l generalizing z with
  | nil => simp
  | cons i l ih =>
    rw [List.foldl_cons, ih, List.length_cons]
    push_cast
    ring

/-- The word which contains the letter `i` exactly `k i` times has length the sum of the `k i`. -/
private theorem length_flatten_replicate {n : ℕ} (k : Fin n → ℕ) :
    ((List.ofFn fun i : Fin n => List.replicate (k i) i).flatten).length = ∑ i, k i := by
  rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
  exact Finset.sum_congr rfl fun i _ => List.length_replicate

/-- The finite-stage descendant coefficient has a zero component in degree `q` unless `q` is the
degree given by the virtual dimension of some class and some degrees in which the insertions are
not zero. -/
theorem finiteBorelDescendantCoefficient_component_eq_zero
    {D β : Type*} [Zero D] {n : ℕ} (d : D) (classes : Finset β)
    (numerical : β → D) (represented : β → Prop)
    (support : ∀ c, c ∈ classes ↔ represented c ∧ numerical c = d)
    {Y B : TopCat} {a b : ℕ} (stage : FiniteBorelDescendantStage classes n a b Y B)
    (insertions : Fin n → DirectSum ℕ (fun j => ↥(Y.singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j))) (k : Fin n → ℕ) (q : ℕ)
    (hq : ∀ (c : classes) (e : Fin n → ℕ), (∀ i, insertions i (e i) ≠ 0) →
      (q : ℤ) ≠ b + (∑ i, ((e i : ℤ) + 2 * k i)) - 2 * (stage.v c + a)) :
    finiteBorelDescendantCoefficient d classes numerical represented support stage insertions k q =
      0 := by
  classical
  letI := stage.hausdorff
  letI := stage.charts
  letI := stage.compact
  unfold finiteBorelDescendantCoefficient
  by_cases h : d = 0 ∧ n < 3
  · rw [ite_eq_left h]
    rfl
  · rw [ite_eq_right h, DirectSum.sum_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    dsimp only
    split_ifs with ht
    · refine virtualBorelPushforward_component_eq_zero ℂ b _ stage.orientation stage.p _ _ q
        fun j hj => ?_
      obtain ⟨e, he, hsum⟩ := prod_ofFn_component_ne_zero_exists _ j hj
      have he' : ∀ i, insertions i (e i) ≠ 0 := fun i hi =>
        he i ((directSum_toModule_lof_comp_apply _ _ _).trans
          ((congrArg _ hi).trans (map_zero _)))
      have hne := hq c e he'
      have hfold := (foldl_sigma_fst (A := fun t => rationalChowGroup (stage.M c).X t)
        (fun i t z => stage.psi c i t z)
        (List.ofFn fun i : Fin n => List.replicate (k i) i).flatten
        ⟨stage.v c + a, (Equiv.ofBijective _ (stage.homotopy c)).symm (stage.cone c)⟩).trans
        (congrArg (fun l : ℕ => stage.v c + a - (l : ℤ)) (length_flatten_replicate k))
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hne
      intro hj'
      apply hne
      have hj'' : (q : ℤ) = b + j - 2 * (stage.v c + a - ((∑ i, k i : ℕ) : ℤ)) :=
        hj'.trans (by
          rw [Nat.cast_mul, Int.toNat_of_nonneg ht]
          exact congrArg (fun t : ℤ => (b : ℤ) + j - 2 * t) hfold)
      rw [hj'', hsum]
      push_cast
      ring
    · rfl

/-- The finite-stage descendant coefficient vanishes by convention in the unstable
range: numerical degree zero with fewer than three markings. -/
theorem finiteBorelDescendantCoefficient_eq_zero_of_unstable
    {D β : Type*} [Zero D] {n : ℕ} (d : D) (classes : Finset β)
    (numerical : β → D) (represented : β → Prop)
    (support : ∀ c, c ∈ classes ↔ represented c ∧ numerical c = d)
    {Y B : TopCat} {a b : ℕ} (stage : FiniteBorelDescendantStage classes n a b Y B)
    (insertions : Fin n → DirectSum ℕ (fun j => ↥(Y.singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j))) (k : Fin n → ℕ)
    (h : d = 0 ∧ n < 3) :
    finiteBorelDescendantCoefficient d classes numerical represented support stage insertions k =
      0 := by
  classical
  unfold finiteBorelDescendantCoefficient
  rw [ite_eq_left h]

end HodgeAtoms
