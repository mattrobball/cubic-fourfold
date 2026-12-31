module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Basic
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.exponent_cone
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_link
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_value
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_basis_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

public noncomputable section

open scoped Classical
open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

set_option cleanup.letToHave false

/-- A submonoid equipped with an additive real energy that is positive on nonzero elements and has
finite sublevel sets has finitely many decompositions of each element into nonzero elements. -/
theorem finite_decompositions_of_energy {G : Type*} [AddCommMonoid G] (D : AddSubmonoid G)
    (e : D →+ ℝ) (he_pos : ∀ x : D, x ≠ 0 → 0 < e x)
    (he_fin : ∀ B : ℝ, {x : D | e x < B}.Finite) :
    ∀ x ∈ D, {fs : List G | (∀ y ∈ fs, y ∈ D ∧ y ≠ 0) ∧ fs.sum = x}.Finite := by
  intro x hx
  have he_nonneg : ∀ y : D, 0 ≤ e y := by
    intro y
    by_cases hy : y = 0
    · rw [hy, map_zero]
    · exact (he_pos y hy).le
  have he_list_le : ∀ (l : List G) (hl : ∀ y ∈ l, y ∈ D) (y : G) (hy : y ∈ l),
      e ⟨y, hl y hy⟩ ≤ e ⟨l.sum, D.list_sum_mem hl⟩ := by
    intro l
    induction l with
    | nil => intro _ y hy; cases hy
    | cons a xs ih =>
        intro hl y hy
        have ha : a ∈ D := hl a List.mem_cons_self
        have hxs : ∀ z ∈ xs, z ∈ D := fun z hz => hl z (List.mem_cons_of_mem a hz)
        have hsum_eq : (⟨(a :: xs).sum, D.list_sum_mem hl⟩ : D) =
            ⟨a, ha⟩ + ⟨xs.sum, D.list_sum_mem hxs⟩ := by
          apply Subtype.ext
          exact List.sum_cons
        rw [hsum_eq, map_add]
        rcases List.mem_cons.mp hy with rfl | hyxs
        · linarith [he_nonneg ⟨xs.sum, D.list_sum_mem hxs⟩]
        · linarith [ih hxs y hyxs, he_nonneg ⟨a, ha⟩]
  let xD : D := ⟨x, hx⟩
  have hS : {y : D | y ≠ 0 ∧ e y ≤ e xD}.Finite :=
    (he_fin (e xD + 1)).subset fun y hy => show e y < e xD + 1 by linarith [hy.2]
  let Sfin : Finset D := hS.toFinset
  by_cases hSne : Sfin.Nonempty
  · obtain ⟨y₀, hy₀, hmin⟩ := Finset.exists_min_image Sfin e hSne
    have hε : 0 < e y₀ := he_pos y₀ ((Set.Finite.mem_toFinset _).mp hy₀).1
    obtain ⟨N, hN⟩ := exists_nat_ge (e xD / e y₀)
    have hlen_bound : ∀ (fs : List G) (hfs : ∀ y ∈ fs, y ∈ D ∧ y ≠ 0),
        (∀ y (hy : y ∈ fs), (⟨y, (hfs y hy).1⟩ : D) ∈ Sfin) →
        (fs.length : ℝ) * e y₀ ≤ e ⟨fs.sum, D.list_sum_mem fun y hy => (hfs y hy).1⟩ := by
      intro fs
      induction fs with
      | nil =>
          intro _ _
          have h0 : (⟨([] : List G).sum, D.list_sum_mem fun _ hy => by cases hy⟩ : D) = 0 :=
            Subtype.ext rfl
          rw [h0, map_zero]
          simp
      | cons a xs ih =>
          intro hfs hmem
          have haD : a ∈ D := (hfs a List.mem_cons_self).1
          have hxs : ∀ y ∈ xs, y ∈ D ∧ y ≠ 0 :=
            fun y hy => hfs y (List.mem_cons_of_mem a hy)
          have hxs_mem : ∀ y (hy : y ∈ xs), (⟨y, (hxs y hy).1⟩ : D) ∈ Sfin :=
            fun y hy => hmem y (List.mem_cons_of_mem a hy)
          have hsum_eq : (⟨(a :: xs).sum, D.list_sum_mem fun y hy => (hfs y hy).1⟩ : D) =
              ⟨a, haD⟩ + ⟨xs.sum, D.list_sum_mem fun y hy => (hxs y hy).1⟩ :=
            Subtype.ext List.sum_cons
          rw [hsum_eq, map_add, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
          have ha_ge : e y₀ ≤ e ⟨a, haD⟩ := hmin _ (hmem a List.mem_cons_self)
          linarith [ih hxs hxs_mem]
    refine ((List.finite_length_le ↥Sfin N).image (List.map fun z : ↥Sfin => z.1.1)).subset ?_
    rintro fs ⟨hfs, hsum⟩
    have hmem : ∀ y (hy : y ∈ fs), (⟨y, (hfs y hy).1⟩ : D) ∈ Sfin := by
      intro y hy
      rw [Set.Finite.mem_toFinset]
      refine ⟨fun h0 => (hfs y hy).2 (congrArg Subtype.val h0), ?_⟩
      have hle := he_list_le fs (fun z hz => (hfs z hz).1) y hy
      have hxeq : (⟨fs.sum, D.list_sum_mem fun z hz => (hfs z hz).1⟩ : D) = xD :=
        Subtype.ext hsum
      rwa [hxeq] at hle
    refine ⟨fs.attach.map fun y => ⟨⟨y.1, (hfs y.1 y.2).1⟩, hmem y.1 y.2⟩, ?_, ?_⟩
    · show (fs.attach.map _).length ≤ N
      rw [List.length_map, List.length_attach]
      have hmul := hlen_bound fs hfs hmem
      have hxeq : (⟨fs.sum, D.list_sum_mem fun z hz => (hfs z hz).1⟩ : D) = xD :=
        Subtype.ext hsum
      rw [hxeq] at hmul
      have hdiv : (fs.length : ℝ) ≤ e xD / e y₀ := (le_div_iff₀ hε).mpr hmul
      exact_mod_cast hdiv.trans hN
    · rw [List.map_map]
      exact List.attach_map_subtype_val fs
  · refine (Set.finite_singleton ([] : List G)).subset ?_
    rintro fs ⟨hfs, hsum⟩
    rw [Set.mem_singleton_iff]
    cases fs with
    | nil => rfl
    | cons a xs =>
        exfalso
        have haD : a ∈ D := (hfs a List.mem_cons_self).1
        have ha_mem : (⟨a, haD⟩ : D) ∈ Sfin := by
          rw [Set.Finite.mem_toFinset]
          refine ⟨fun h0 => (hfs a List.mem_cons_self).2 (congrArg Subtype.val h0), ?_⟩
          have hle := he_list_le (a :: xs) (fun z hz => (hfs z hz).1) a List.mem_cons_self
          have hxeq : (⟨(a :: xs).sum, D.list_sum_mem fun z hz => (hfs z hz).1⟩ : D) = xD :=
            Subtype.ext hsum
          rwa [hxeq] at hle
        exact hSne ⟨⟨a, haD⟩, ha_mem⟩

/-- If two submonoids each have finitely many decompositions of every element into nonzero
elements, then so does their product submonoid. -/
theorem finite_decompositions_prod {G₁ G₂ : Type*} [AddCommMonoid G₁] [AddCommMonoid G₂]
    (A₁ : AddSubmonoid G₁) (A₂ : AddSubmonoid G₂)
    (h₁ : ∀ x ∈ A₁, {fs : List G₁ | (∀ y ∈ fs, y ∈ A₁ ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (h₂ : ∀ x ∈ A₂, {fs : List G₂ | (∀ y ∈ fs, y ∈ A₂ ∧ y ≠ 0) ∧ fs.sum = x}.Finite) :
    ∀ x ∈ A₁.prod A₂,
      {fs : List (G₁ × G₂) | (∀ y ∈ fs, y ∈ A₁.prod A₂ ∧ y ≠ 0) ∧ fs.sum = x}.Finite := by
  rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
  have hfilter_sum₁ : ∀ (l : List G₁), (l.filter (fun a => decide (a ≠ 0))).sum = l.sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a xs ih =>
        rw [List.filter_cons]
        by_cases ha : a = 0
        · rw [ite_eq_right (by simp [ha]), List.sum_cons, ha, zero_add, ih]
        · rw [ite_eq_left (by simp [ha]), List.sum_cons, List.sum_cons, ih]
  have hfilter_sum₂ : ∀ (l : List G₂), (l.filter (fun a => decide (a ≠ 0))).sum = l.sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a xs ih =>
        rw [List.filter_cons]
        by_cases ha : a = 0
        · rw [ite_eq_right (by simp [ha]), List.sum_cons, ha, zero_add, ih]
        · rw [ite_eq_left (by simp [ha]), List.sum_cons, List.sum_cons, ih]
  have hmap_fst_sum : ∀ (fs : List (G₁ × G₂)), (fs.map Prod.fst).sum = fs.sum.1 := by
    intro fs
    induction fs with
    | nil => rfl
    | cons y ys ih => simp [ih]
  have hmap_snd_sum : ∀ (fs : List (G₁ × G₂)), (fs.map Prod.snd).sum = fs.sum.2 := by
    intro fs
    induction fs with
    | nil => rfl
    | cons y ys ih => simp [ih]
  have hfilter_len : ∀ (fs : List (G₁ × G₂)), (∀ y ∈ fs, y ≠ 0) →
      fs.length ≤ ((fs.map Prod.fst).filter (fun a => decide (a ≠ 0))).length +
        ((fs.map Prod.snd).filter (fun b => decide (b ≠ 0))).length := by
    intro fs
    induction fs with
    | nil => intro _; simp
    | cons y ys ih =>
        intro hfs
        have hy : y ≠ 0 := hfs y List.mem_cons_self
        have hys := ih fun z hz => hfs z (List.mem_cons_of_mem y hz)
        rw [List.length_cons, List.map_cons, List.filter_cons, List.map_cons, List.filter_cons]
        by_cases h1 : y.1 = 0
        · have h2 : y.2 ≠ 0 := fun h2 => hy (Prod.ext h1 h2)
          rw [ite_eq_right (by simp [h1]), ite_eq_left (by simp [h2]), List.length_cons]
          omega
        · by_cases h2 : y.2 = 0
          · rw [ite_eq_left (by simp [h1]), ite_eq_right (by simp [h2]), List.length_cons]
            omega
          · rw [ite_eq_left (by simp [h1]), ite_eq_left (by simp [h2]), List.length_cons,
              List.length_cons]
            omega
  let S₁ : Finset (List G₁) := (h₁ x₁ hx₁).toFinset
  let S₂ : Finset (List G₂) := (h₂ x₂ hx₂).toFinset
  let N₁ : ℕ := S₁.sup List.length
  let N₂ : ℕ := S₂.sup List.length
  let E₁ : Finset G₁ := insert 0 (S₁.biUnion List.toFinset)
  let E₂ : Finset G₂ := insert 0 (S₂.biUnion List.toFinset)
  let E : Finset (G₁ × G₂) := E₁ ×ˢ E₂
  refine ((List.finite_length_le ↥E (N₁ + N₂)).image (List.map Subtype.val)).subset ?_
  rintro fs ⟨hfs, hsum⟩
  let fs₁ := (fs.map Prod.fst).filter (fun a => decide (a ≠ 0))
  let fs₂ := (fs.map Prod.snd).filter (fun b => decide (b ≠ 0))
  have hfs₁ : fs₁ ∈ S₁ := by
    rw [Set.Finite.mem_toFinset]
    refine ⟨?_, ?_⟩
    · intro a ha
      rw [List.mem_filter] at ha
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha.1
      exact ⟨(hfs y hy).1.1, of_decide_eq_true ha.2⟩
    · dsimp only [fs₁]
      rw [hfilter_sum₁, hmap_fst_sum, hsum]
  have hfs₂ : fs₂ ∈ S₂ := by
    rw [Set.Finite.mem_toFinset]
    refine ⟨?_, ?_⟩
    · intro b hb
      rw [List.mem_filter] at hb
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb.1
      exact ⟨(hfs y hy).1.2, of_decide_eq_true hb.2⟩
    · dsimp only [fs₂]
      rw [hfilter_sum₂, hmap_snd_sum, hsum]
  have hmemE : ∀ y ∈ fs, y ∈ E := by
    intro y hy
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · by_cases hy1 : y.1 = 0
      · rw [hy1]; exact Finset.mem_insert_self 0 _
      · refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨fs₁, hfs₁, ?_⟩)
        rw [List.mem_toFinset, List.mem_filter]
        exact ⟨List.mem_map.mpr ⟨y, hy, rfl⟩, decide_eq_true hy1⟩
    · by_cases hy2 : y.2 = 0
      · rw [hy2]; exact Finset.mem_insert_self 0 _
      · refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨fs₂, hfs₂, ?_⟩)
        rw [List.mem_toFinset, List.mem_filter]
        exact ⟨List.mem_map.mpr ⟨y, hy, rfl⟩, decide_eq_true hy2⟩
  refine ⟨fs.attach.map fun y => ⟨y.1, hmemE y.1 y.2⟩, ?_, ?_⟩
  · show (fs.attach.map _).length ≤ N₁ + N₂
    rw [List.length_map, List.length_attach]
    have hlen : fs.length ≤ fs₁.length + fs₂.length :=
      hfilter_len fs fun y hy => (hfs y hy).2
    have h1le : fs₁.length ≤ N₁ := Finset.le_sup (f := List.length) hfs₁
    have h2le : fs₂.length ≤ N₂ := Finset.le_sup (f := List.length) hfs₂
    omega
  · rw [List.map_map]
    exact List.attach_map_subtype_val fs

/-- Every monomial `m : K →₀ ℕ` has finitely many decompositions into nonzero monomials. -/
theorem finite_decompositions_finsupp {K : Type*} (m : K →₀ ℕ) :
    {fs : List (K →₀ ℕ) | (∀ y ∈ fs, y ∈ (⊤ : AddSubmonoid (K →₀ ℕ)) ∧ y ≠ 0) ∧ fs.sum = m}.Finite := by
  let rk : (K →₀ ℕ) →+ ℤ :=
    { toFun := fun n => (n.degree : ℤ)
      map_zero' := by simp
      map_add' := fun a b => by simp }
  refine finite_decompositions (⊤ : AddSubmonoid (K →₀ ℕ)) rk ?_ ?_ m trivial
  · intro y _ hy
    have hpos : 0 < y.degree := Nat.pos_of_ne_zero fun h => hy ((Finsupp.degree_eq_zero_iff y).mp h)
    show (0 : ℤ) < (y.degree : ℤ)
    exact_mod_cast hpos
  · intro x _
    refine (finsupp_le_finite_heat x).subset ?_
    rintro y ⟨_, y', _, rfl⟩ j
    exact Nat.le_add_right (y j) (y' j)

/-- If `D × (K →₀ ℕ)` has finitely many nonzero decompositions of every element and
`C : D × (K →₀ ℕ) → ℕ` vanishes at `(0, 0)` and is superadditive, then any submonoid `Au` of
`(Λ × ℤ) × (K →₀ ℕ)` cut out by `d ∈ D` and `-C(d, m) ≤ k` has finitely many nonzero
decompositions of every element. -/
theorem finite_decompositions_of_superadditive_bound {Λ K : Type} [AddCommGroup Λ]
    (D : AddSubmonoid Λ)
    (hDM : ∀ x : D × (K →₀ ℕ),
      {fs : List (D × (K →₀ ℕ)) | (∀ y ∈ fs, y ≠ 0) ∧ fs.sum = x}.Finite)
    (C : D × (K →₀ ℕ) → ℕ) (hC0 : C (0, 0) = 0)
    (hC_super : ∀ x y, C x + C y ≤ C (x + y))
    (Au : AddSubmonoid ((Λ × ℤ) × (K →₀ ℕ)))
    (hAu : ∀ g : (Λ × ℤ) × (K →₀ ℕ),
      g ∈ Au ↔ ∃ hd : g.1.1 ∈ D, -(C (⟨g.1.1, hd⟩, g.2) : ℤ) ≤ g.1.2) :
    ∀ x ∈ Au,
      {fs : List ((Λ × ℤ) × (K →₀ ℕ)) | (∀ y ∈ fs, y ∈ Au ∧ y ≠ 0) ∧ fs.sum = x}.Finite := by
  intro x hx
  rcases x with ⟨⟨d₀, k₀⟩, m₀⟩
  obtain ⟨hd₀, hk₀⟩ := (hAu ((d₀, k₀), m₀)).mp hx
  let x₀ : D × (K →₀ ℕ) := (⟨d₀, hd₀⟩, m₀)
  let S₀ : Finset (List (D × (K →₀ ℕ))) := (hDM x₀).toFinset
  let N_dm : ℕ := S₀.sup List.length
  let B : ℕ := (k₀ + (C x₀ : ℤ)).toNat
  let E_dm : Finset (D × (K →₀ ℕ)) := insert 0 (S₀.biUnion List.toFinset)
  let E_k : Finset ℤ := Finset.Icc (-(C x₀ : ℤ)) (k₀ + (C x₀ : ℤ))
  let E : Finset ((Λ × ℤ) × (K →₀ ℕ)) :=
    (E_dm ×ˢ E_k).image fun p => ((p.1.1.1, p.2), p.1.2)
  let proj : ((Λ × ℤ) × (K →₀ ℕ)) → D × (K →₀ ℕ) :=
    fun y => if h : y.1.1 ∈ D then (⟨y.1.1, h⟩, y.2) else 0
  have hC_list : ∀ l : List (D × (K →₀ ℕ)), (l.map C).sum ≤ C l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons a xs ih =>
        rw [List.map_cons, List.sum_cons, List.sum_cons]
        exact (Nat.add_le_add_left ih (C a)).trans (hC_super a xs.sum)
  have hfilter_sum : ∀ l : List (D × (K →₀ ℕ)),
      (l.filter (fun a => decide (a ≠ 0))).sum = l.sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a xs ih =>
        rw [List.filter_cons]
        by_cases ha : a = 0
        · rw [ite_eq_right (by simp [ha]), List.sum_cons, ha, zero_add, ih]
        · rw [ite_eq_left (by simp [ha]), List.sum_cons, List.sum_cons, ih]
  have hproj_sum : ∀ fs : List ((Λ × ℤ) × (K →₀ ℕ)),
      (∀ y ∈ fs, y.1.1 ∈ D) →
      (fs.map proj).sum.1.1 = fs.sum.1.1 ∧ (fs.map proj).sum.2 = fs.sum.2 := by
    intro fs
    induction fs with
    | nil => intro _; exact ⟨rfl, rfl⟩
    | cons y ys ih =>
        intro hfs
        have hy : y.1.1 ∈ D := hfs y List.mem_cons_self
        have hys := ih fun z hz => hfs z (List.mem_cons_of_mem y hz)
        rw [List.map_cons, List.sum_cons, List.sum_cons]
        refine ⟨?_, ?_⟩
        · simp [proj, hy, hys.1]
        · simp [proj, hy, hys.2]
  have hlen_split : ∀ l : List (D × (K →₀ ℕ)),
      l.length = (l.filter (fun a => decide (a = 0))).length +
        (l.filter (fun a => decide (a ≠ 0))).length := by
    intro l
    induction l with
    | nil => simp
    | cons a xs ih =>
        rw [List.length_cons, List.filter_cons, List.filter_cons]
        by_cases ha : a = 0
        · rw [ite_eq_left (by simp [ha]), ite_eq_right (by simp [ha]), List.length_cons]
          omega
        · rw [ite_eq_right (by simp [ha]), ite_eq_left (by simp [ha]), List.length_cons]
          omega
  let w : ((Λ × ℤ) × (K →₀ ℕ)) → ℤ := fun y => y.1.2 + (C (proj y) : ℤ)
  have hw_sum : ∀ fs : List ((Λ × ℤ) × (K →₀ ℕ)),
      (fs.map w).sum = fs.sum.1.2 + (((fs.map proj).map C).sum : ℤ) := by
    intro fs
    induction fs with
    | nil => simp
    | cons y ys ih =>
        simp only [List.map_cons, List.sum_cons, w, ih, Prod.snd_add, Prod.fst_add, Nat.cast_add]
        ring
  have hw_nonneg : ∀ y : (Λ × ℤ) × (K →₀ ℕ), y ∈ Au → 0 ≤ w y := by
    rintro ⟨⟨a, k⟩, m⟩ hy
    obtain ⟨ha, hk⟩ := (hAu ((a, k), m)).mp hy
    simp only [w, proj, ha, dite_true]
    linarith
  have hw_pos_zero : ∀ y : (Λ × ℤ) × (K →₀ ℕ), y ∈ Au → y ≠ 0 → proj y = 0 → 1 ≤ w y := by
    rintro ⟨⟨a, k⟩, m⟩ hy hyne hproj0
    obtain ⟨ha, hk⟩ := (hAu ((a, k), m)).mp hy
    simp only [proj, ha, dite_true] at hproj0
    have ha0 : a = 0 := congrArg (fun p : D × (K →₀ ℕ) => p.1.1) hproj0
    have hm0 : m = 0 := congrArg Prod.snd hproj0
    have hk0 : k ≠ 0 := fun hk0 => hyne (Prod.ext (Prod.ext ha0 hk0) hm0)
    simp only [w, proj, ha, dite_true, hproj0]
    have hC0' : C 0 = 0 := hC0
    rw [hC0']
    have hk_ge : (0 : ℤ) ≤ k := by
      have hp0 : ((⟨a, ha⟩, m) : D × (K →₀ ℕ)) = (0, 0) := hproj0
      rw [hp0, hC0] at hk
      simpa using hk
    omega
  have hzero_count : ∀ fs : List ((Λ × ℤ) × (K →₀ ℕ)),
      (∀ y ∈ fs, y ∈ Au ∧ y ≠ 0) →
      (((fs.map proj).filter (fun a => decide (a = 0))).length : ℤ) ≤ (fs.map w).sum := by
    intro fs
    induction fs with
    | nil => intro _; simp
    | cons y ys ih =>
        intro hfs
        have hy := hfs y List.mem_cons_self
        have hys := ih fun z hz => hfs z (List.mem_cons_of_mem y hz)
        rw [List.map_cons, List.filter_cons, List.map_cons, List.sum_cons]
        by_cases hpy : proj y = 0
        · rw [ite_eq_left (by simp [hpy]), List.length_cons, Nat.cast_add, Nat.cast_one]
          linarith [hw_pos_zero y hy.1 hy.2 hpy]
        · rw [ite_eq_right (by simp [hpy])]
          linarith [hw_nonneg y hy.1]
  have hw_elem_le : ∀ (fs : List ((Λ × ℤ) × (K →₀ ℕ))),
      (∀ y ∈ fs, 0 ≤ w y) → ∀ y ∈ fs, w y ≤ (fs.map w).sum := by
    intro fs
    induction fs with
    | nil => intro _ y hy; cases hy
    | cons a xs ih =>
        intro hnn y hy
        have ha : 0 ≤ w a := hnn a List.mem_cons_self
        have hxs : ∀ z ∈ xs, 0 ≤ w z := fun z hz => hnn z (List.mem_cons_of_mem a hz)
        have hxs_sum : 0 ≤ (xs.map w).sum := by
          clear ih y hy ha a hnn
          induction xs with
          | nil => simp
          | cons b bs ihb =>
              rw [List.map_cons, List.sum_cons]
              linarith [hxs b List.mem_cons_self, ihb fun z hz => hxs z (List.mem_cons_of_mem b hz)]
        rw [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hy with rfl | hyxs
        · linarith
        · linarith [ih hxs y hyxs]
  refine ((List.finite_length_le ↥E (B + N_dm)).image (List.map Subtype.val)).subset ?_
  rintro fs ⟨hfs, hsum⟩
  have hps : (fs.map proj).sum = x₀ := by
    have h1 := hproj_sum fs fun y hy => ((hAu y).mp (hfs y hy).1).1
    apply Prod.ext
    · apply Subtype.ext
      exact h1.1.trans (congrArg (fun p : (Λ × ℤ) × (K →₀ ℕ) => p.1.1) hsum)
    · exact h1.2.trans (congrArg Prod.snd hsum)
  have hC_bound : ((fs.map proj).map C).sum ≤ C x₀ := by
    rw [← hps]
    exact hC_list (fs.map proj)
  have hfs_dm : (fs.map proj).filter (fun a => decide (a ≠ 0)) ∈ S₀ := by
    rw [Set.Finite.mem_toFinset]
    refine ⟨fun a ha => of_decide_eq_true (List.mem_filter.mp ha).2, ?_⟩
    rw [hfilter_sum, hps]
  have hw_total : (fs.map w).sum ≤ k₀ + (C x₀ : ℤ) := by
    rw [hw_sum, hsum]
    have hCZ : (((fs.map proj).map C).sum : ℤ) ≤ (C x₀ : ℤ) := by exact_mod_cast hC_bound
    linarith
  have hmemE : ∀ y ∈ fs, y ∈ E := by
    intro y hy
    have hyAu := (hAu y).mp (hfs y hy).1
    have hpy_mem : proj y ∈ E_dm := by
      by_cases h0 : proj y = 0
      · rw [h0]; exact Finset.mem_insert_self 0 _
      · refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨_, hfs_dm, ?_⟩)
        rw [List.mem_toFinset, List.mem_filter]
        exact ⟨List.mem_map.mpr ⟨y, hy, rfl⟩, decide_eq_true h0⟩
    have hCy_le : C (proj y) ≤ C x₀ := by
      have hmemC : C (proj y) ∈ (fs.map proj).map C :=
        List.mem_map.mpr ⟨proj y, List.mem_map.mpr ⟨y, hy, rfl⟩, rfl⟩
      exact (List.le_sum_of_mem hmemC).trans hC_bound
    have hyk_mem : y.1.2 ∈ E_k := by
      rw [Finset.mem_Icc]
      refine ⟨?_, ?_⟩
      · have h1 : -(C (proj y) : ℤ) ≤ y.1.2 := by
          rcases y with ⟨⟨a, k⟩, m⟩
          rcases hyAu with ⟨ha, hk⟩
          simpa [proj, ha] using hk
        have hCyZ : (C (proj y) : ℤ) ≤ (C x₀ : ℤ) := by exact_mod_cast hCy_le
        linarith
      · have hwle := hw_elem_le fs (fun z hz => hw_nonneg z (hfs z hz).1) y hy
        have hCnn : (0 : ℤ) ≤ (C (proj y) : ℤ) := Nat.cast_nonneg _
        have : y.1.2 ≤ w y := by dsimp [w]; linarith
        linarith
    refine Finset.mem_image.mpr ⟨(proj y, y.1.2), Finset.mem_product.mpr ⟨hpy_mem, hyk_mem⟩, ?_⟩
    rcases y with ⟨⟨a, k⟩, m⟩
    rcases hyAu with ⟨ha, _⟩
    simp [proj, ha]
  refine ⟨fs.attach.map fun y => ⟨y.1, hmemE y.1 y.2⟩, ?_, ?_⟩
  · show (fs.attach.map _).length ≤ B + N_dm
    rw [List.length_map, List.length_attach]
    have h1 := hlen_split (fs.map proj)
    rw [List.length_map] at h1
    have h2 : ((fs.map proj).filter (fun a => decide (a ≠ 0))).length ≤ N_dm :=
      Finset.le_sup (f := List.length) hfs_dm
    have h3Z : (((fs.map proj).filter (fun a => decide (a = 0))).length : ℤ) ≤ k₀ + (C x₀ : ℤ) :=
      (hzero_count fs hfs).trans hw_total
    have h3 : ((fs.map proj).filter (fun a => decide (a = 0))).length ≤ B := by
      have hk0_nn : 0 ≤ k₀ + (C x₀ : ℤ) := by linarith
      omega
    omega
  · rw [List.map_map]
    exact List.attach_map_subtype_val fs

/-- Given a submonoid `D` with finite nonzero decompositions and no nontrivial opposite pairs,
together with a natural lower-bound function `c₀ : D × (K →₀ ℕ) → ℕ` vanishing at `(0, 0)`, there
exist a superadditive majorant `C` with `C (0, 0) = 0` and an `AddSubmonoid`
`Au ⊆ (Λ × ℤ) × (K →₀ ℕ)` cut out by `d ∈ D` and `-C(d, m) ≤ k`, such that every element of `Au`
has finitely many decompositions into nonzero elements of `Au`. -/
theorem exists_superadditive_cone_of_lowerBound {Λ K : Type} [AddCommGroup Λ]
    (D : AddSubmonoid Λ)
    (hD : ∀ x ∈ D, {fs : List Λ | (∀ y ∈ fs, y ∈ D ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (hD0 : ∀ a b, a ∈ D → b ∈ D → a + b = 0 → a = 0)
    (c₀ : D × (K →₀ ℕ) → ℕ) (hc₀0 : c₀ (0, 0) = 0) :
    ∃ (C : D × (K →₀ ℕ) → ℕ) (Au : AddSubmonoid ((Λ × ℤ) × (K →₀ ℕ))),
      C (0, 0) = 0 ∧
      (∀ x, c₀ x ≤ C x) ∧
      (∀ x y, C x + C y ≤ C (x + y)) ∧
      (∀ g : (Λ × ℤ) × (K →₀ ℕ),
        g ∈ Au ↔ ∃ hd : g.1.1 ∈ D, -(C (⟨g.1.1, hd⟩, g.2) : ℤ) ≤ g.1.2) ∧
      (∀ x ∈ Au,
        {fs : List ((Λ × ℤ) × (K →₀ ℕ)) | (∀ y ∈ fs, y ∈ Au ∧ y ≠ 0) ∧ fs.sum = x}.Finite) := by
  have hprod := finite_decompositions_prod D (⊤ : AddSubmonoid (K →₀ ℕ)) hD
    (fun m _ => finite_decompositions_finsupp m)
  let embDM : D × (K →₀ ℕ) → Λ × (K →₀ ℕ) := fun p => (p.1.1, p.2)
  have hemb_inj : Function.Injective embDM := by
    rintro ⟨⟨a₁, ha₁⟩, m₁⟩ ⟨⟨a₂, ha₂⟩, m₂⟩ h
    simp only [embDM, Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) h.2
  have hemb_sum : ∀ l : List (D × (K →₀ ℕ)), (l.map embDM).sum = embDM l.sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a xs ih => simp [embDM, ih]
  have hDM : ∀ x : D × (K →₀ ℕ),
      {fs : List (D × (K →₀ ℕ)) | (∀ y ∈ fs, y ≠ 0) ∧ fs.sum = x}.Finite := by
    intro x
    refine (hprod (embDM x) ⟨x.1.2, trivial⟩).preimage
      (List.map_injective_iff.mpr hemb_inj).injOn |>.subset ?_
    rintro fs ⟨hfs, hsum⟩
    refine ⟨?_, ?_⟩
    · intro z hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
      refine ⟨⟨y.1.2, trivial⟩, fun h0 => hfs y hy (hemb_inj h0)⟩
    · rw [hemb_sum, hsum]
  have hC_exists : ∃ C : D × (K →₀ ℕ) → ℕ,
      C (0, 0) = 0 ∧ (∀ x, c₀ x ≤ C x) ∧ (∀ x y, C x + C y ≤ C (x + y)) := by
    let decomp : D × (K →₀ ℕ) → Finset (List (D × (K →₀ ℕ))) := fun x => (hDM x).toFinset
    have hdecomp_ne : ∀ x : D × (K →₀ ℕ), (decomp x).Nonempty := by
      intro x
      by_cases hx : x = 0
      · refine ⟨[], ?_⟩
        rw [Set.Finite.mem_toFinset]
        exact ⟨fun _ hy => (by cases hy), hx.symm⟩
      · refine ⟨[x], ?_⟩
        rw [Set.Finite.mem_toFinset]
        exact ⟨fun y hy => by rw [List.mem_singleton.mp hy]; exact hx, List.sum_singleton⟩
    refine ⟨fun x => (decomp x).sup fun fs => (fs.map c₀).sum, ?_, ?_, ?_⟩
    · refine Nat.eq_zero_of_le_zero (Finset.sup_le fun fs hfs => ?_)
      have hmem := (Set.Finite.mem_toFinset _).mp hfs
      cases fs with
      | nil => simp
      | cons a xs =>
          exfalso
          have hsum0 : a + xs.sum = (0, 0) := by
            simpa [List.sum_cons] using hmem.2
          have ha1 : a.1.1 + xs.sum.1.1 = 0 := congrArg (fun p : D × (K →₀ ℕ) => p.1.1) hsum0
          have ha2 : a.2 + xs.sum.2 = 0 := congrArg Prod.snd hsum0
          have h1 : a.1 = 0 := Subtype.ext (hD0 a.1.1 xs.sum.1.1 a.1.2 xs.sum.1.2 ha1)
          have h2 : a.2 = 0 := (add_eq_zero.mp ha2).1
          exact hmem.1 a List.mem_cons_self (Prod.ext h1 h2)
    · intro x
      by_cases hx : x = 0
      · rw [hx]
        change c₀ (0, 0) ≤ _
        rw [hc₀0]
        exact Nat.zero_le _
      · have hxmem : [x] ∈ decomp x := by
          rw [Set.Finite.mem_toFinset]
          exact ⟨fun y hy => by rw [List.mem_singleton.mp hy]; exact hx, List.sum_singleton⟩
        simpa using Finset.le_sup (f := fun fs : List (D × (K →₀ ℕ)) => (fs.map c₀).sum) hxmem
    · intro x y
      obtain ⟨fs₁, hfs₁, h1⟩ := Finset.exists_mem_eq_sup (decomp x) (hdecomp_ne x)
        (fun fs => (fs.map c₀).sum)
      obtain ⟨fs₂, hfs₂, h2⟩ := Finset.exists_mem_eq_sup (decomp y) (hdecomp_ne y)
        (fun fs => (fs.map c₀).sum)
      have h1' := (Set.Finite.mem_toFinset _).mp hfs₁
      have h2' := (Set.Finite.mem_toFinset _).mp hfs₂
      have happ : fs₁ ++ fs₂ ∈ decomp (x + y) := by
        rw [Set.Finite.mem_toFinset]
        refine ⟨fun z hz => ?_, by rw [List.sum_append, h1'.2, h2'.2]⟩
        rcases List.mem_append.mp hz with hz1 | hz2
        · exact h1'.1 z hz1
        · exact h2'.1 z hz2
      have hle := Finset.le_sup (f := fun fs : List (D × (K →₀ ℕ)) => (fs.map c₀).sum) happ
      rw [List.map_append, List.sum_append] at hle
      dsimp only
      rw [h1, h2]
      exact hle
  obtain ⟨C, hC0, hc₀_le, hC_super⟩ := hC_exists
  let Au : AddSubmonoid ((Λ × ℤ) × (K →₀ ℕ)) :=
    { carrier := {g | ∃ hd : g.1.1 ∈ D, -(C (⟨g.1.1, hd⟩, g.2) : ℤ) ≤ g.1.2}
      zero_mem' := ⟨D.zero_mem, by
        show -(C (0, 0) : ℤ) ≤ 0
        rw [hC0]
        simp⟩
      add_mem' := by
        rintro ⟨⟨a₁, k₁⟩, m₁⟩ ⟨⟨a₂, k₂⟩, m₂⟩ ⟨ha₁, hk₁⟩ ⟨ha₂, hk₂⟩
        refine ⟨D.add_mem ha₁ ha₂, ?_⟩
        have hsup := hC_super (⟨a₁, ha₁⟩, m₁) (⟨a₂, ha₂⟩, m₂)
        show -(C ((⟨a₁, ha₁⟩, m₁) + (⟨a₂, ha₂⟩, m₂)) : ℤ) ≤ k₁ + k₂
        have hsupZ : (C (⟨a₁, ha₁⟩, m₁) : ℤ) + (C (⟨a₂, ha₂⟩, m₂) : ℤ) ≤
            (C ((⟨a₁, ha₁⟩, m₁) + (⟨a₂, ha₂⟩, m₂)) : ℤ) := by exact_mod_cast hsup
        linarith }
  exact ⟨C, Au, hC0, hc₀_le, hC_super, fun _ => Iff.rfl,
    finite_decompositions_of_superadditive_bound D hDM C hC0 hC_super Au (fun _ => Iff.rfl)⟩

/-- Existence of a curve-class-split `OrdinaryFourierSolutionValue` for inputs supported on a
positive-energy submonoid `D` with a `k`-lower bound `c₀` and matching cohomology parity, together
with a superadditive lower bound `C` on the `k`-support of the output. -/
theorem ordinaryFourierSolutionValue_splitCurveClass_exists
    (Y : SmoothProjectiveComplexVariety)
    {M Λ K : Type} [AddCommGroup M] [AddCommGroup Λ] [LinearOrder K] [Nonempty K]
    (DM : AddSubmonoid M) (eM : DM →+ ℝ)
    (heM_pos : ∀ x : DM, x ≠ 0 → 0 < eM x)
    (heM_fin : ∀ B : ℝ, {x : DM | eM x < B}.Finite)
    (D : AddSubmonoid Λ) (eD : D →+ ℝ)
    (heD_pos : ∀ x : D, x ≠ 0 → 0 < eD x)
    (heD_fin : ∀ B : ℝ, {x : D | eD x < B}.Finite)
    (theta : K → ℤ)
    (emb : effectiveNumericalCurveClasses Y.structureMap → M)
    (hemb_inj : Function.Injective emb)
    (hemb_mem : ∀ β, emb β ∈ DM)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (τ : (Λ × ℤ) → (K →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : (Λ × ℤ) → (K →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (c₀ : D × (K →₀ ℕ) → ℕ) (hc₀0 : c₀ (0, 0) = 0)
    (hτD : ∀ d k m, d ∉ D → τ (d, k) m = 0)
    (hτk : ∀ (d : D) k m, k < -(c₀ (d, m) : ℤ) → τ (d.1, k) m = 0)
    (hτ00 : τ 0 0 = 0)
    (hvD : ∀ d k m, d ∉ D → v (d, k) m = 0)
    (hvk : ∀ (d : D) k m, k < -(c₀ (d, m) : ℤ) → v (d.1, k) m = 0)
    (hparity : ∀ l m (n : ℕ), (τ l m) n ≠ 0 →
      (Odd n ↔ Odd (m.sum fun j k => (k : ℤ) * theta j))) :
    ∃ (C : D × (K →₀ ℕ) → ℕ)
      (out' : (M × (Λ × ℤ)) → (K →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ),
      OrdinaryFourierSolutionValue Y theta (fun β => (emb β, (0 : Λ × ℤ))) character
        (fun q n => if q.1 = 0 then τ q.2 n else 0)
        (fun q n => if q.1 = 0 then v q.2 n else 0) out' ∧
      ∀ μ d k m z, out' (μ, (d, k)) m z ≠ 0 →
        μ ∈ DM ∧ ∃ hd : d ∈ D, -(C (⟨d, hd⟩, m) : ℤ) ≤ k := by
  obtain ⟨B, cor, hIn⟩ := ordinaryFSInputsExist Y
  obtain ⟨N, b, deg, _, _, _, hb⟩ := exists_homogeneousBasis_with_one Y
  have hDM_fin := finite_decompositions_of_energy DM eM heM_pos heM_fin
  have hD_fin := finite_decompositions_of_energy D eD heD_pos heD_fin
  have hD0 : ∀ a b, a ∈ D → b ∈ D → a + b = 0 → a = 0 := by
    intro a b ha hb hab
    by_contra ha0
    have hpa : 0 < eD ⟨a, ha⟩ := heD_pos ⟨a, ha⟩ (fun h => ha0 (congrArg Subtype.val h))
    have hnb : 0 ≤ eD ⟨b, hb⟩ := by
      by_cases hb0 : (⟨b, hb⟩ : D) = 0
      · rw [hb0, map_zero]
      · exact (heD_pos ⟨b, hb⟩ hb0).le
    have hsum0 : (⟨a, ha⟩ : D) + ⟨b, hb⟩ = 0 := Subtype.ext hab
    have he0 : eD ⟨a, ha⟩ + eD ⟨b, hb⟩ = 0 := by
      rw [← map_add, hsum0, map_zero]
    linarith
  obtain ⟨C, Au, hC0, hc₀_le, _, hAu_iff, hAu_fin⟩ :=
    exists_superadditive_cone_of_lowerBound D hD_fin hD0 c₀ hc₀0
  let eAssoc : (M × (Λ × ℤ)) × (K →₀ ℕ) ≃+ M × ((Λ × ℤ) × (K →₀ ℕ)) :=
    { toFun := fun x => (x.1.1, (x.1.2, x.2))
      invFun := fun y => ((y.1, y.2.1), y.2.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
      map_add' := fun _ _ => rfl }
  let A' : AddSubmonoid ((M × (Λ × ℤ)) × (K →₀ ℕ)) :=
    (DM.prod Au).comap eAssoc.toAddMonoidHom
  have hA' : ∀ x ∈ A',
      {fs : List ((M × (Λ × ℤ)) × (K →₀ ℕ)) | (∀ y ∈ fs, y ∈ A' ∧ y ≠ 0) ∧ fs.sum = x}.Finite := by
    have hprod := finite_decompositions_prod DM Au hDM_fin hAu_fin
    intro x hx
    refine (hprod (eAssoc x) hx).preimage
      (List.map_injective_iff.mpr eAssoc.injective).injOn |>.subset ?_
    rintro fs ⟨hfs, hsum⟩
    refine ⟨?_, ?_⟩
    · intro z hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
      exact ⟨(hfs y hy).1, fun h0 => (hfs y hy).2 (eAssoc.injective (h0.trans (map_zero eAssoc).symm))⟩
    · have heAssoc_sum : ∀ l : List ((M × (Λ × ℤ)) × (K →₀ ℕ)),
          (l.map eAssoc).sum = eAssoc l.sum := by
        intro l
        induction l with
        | nil => exact (map_zero eAssoc).symm
        | cons a xs ih => rw [List.map_cons, List.sum_cons, List.sum_cons, ih, map_add]
      rw [heAssoc_sum, hsum]
  let a₀ : K := Classical.arbitrary K
  have hτ'supp : ∀ l m, (l, m) ∉ A' →
      (if l.1 = 0 then τ l.2 m else 0) = 0 := by
    rintro ⟨μ, d, k⟩ m hnot
    by_cases hμ : μ = 0
    · subst hμ
      rw [ite_eq_left rfl]
      by_cases hd : d ∈ D
      · by_cases hk : k < -(c₀ (⟨d, hd⟩, m) : ℤ)
        · exact hτk ⟨d, hd⟩ k m hk
        · exfalso
          apply hnot
          refine ⟨DM.zero_mem, (hAu_iff ((d, k), m)).mpr ⟨hd, ?_⟩⟩
          have hleZ : (c₀ (⟨d, hd⟩, m) : ℤ) ≤ (C (⟨d, hd⟩, m) : ℤ) :=
            by exact_mod_cast hc₀_le (⟨d, hd⟩, m)
          linarith
      · exact hτD d k m hd
    · exact ite_eq_right hμ
  have hv'supp : ∀ l m, (l, m) ∉ A' →
      (if l.1 = 0 then v l.2 m else 0) = 0 := by
    rintro ⟨μ, d, k⟩ m hnot
    by_cases hμ : μ = 0
    · subst hμ
      rw [ite_eq_left rfl]
      by_cases hd : d ∈ D
      · by_cases hk : k < -(c₀ (⟨d, hd⟩, m) : ℤ)
        · exact hvk ⟨d, hd⟩ k m hk
        · exfalso
          apply hnot
          refine ⟨DM.zero_mem, (hAu_iff ((d, k), m)).mpr ⟨hd, ?_⟩⟩
          have hleZ : (c₀ (⟨d, hd⟩, m) : ℤ) ≤ (C (⟨d, hd⟩, m) : ℤ) :=
            by exact_mod_cast hc₀_le (⟨d, hd⟩, m)
          linarith
      · exact hvD d k m hd
    · exact ite_eq_right hμ
  have hsol := ordinaryFourierSolutionValue_familyValue Y B cor b deg theta
    (fun β => (emb β, (0 : Λ × ℤ))) character A' hA'
    (fun x => (Set.finite_singleton x.1).preimage hemb_inj.injOn |>.subset fun β hβ =>
      congrArg Prod.fst hβ)
    (fun β => ⟨hemb_mem β, (hAu_iff ((0, 0), 0)).mpr ⟨D.zero_mem, by
      show -(C (0, 0) : ℤ) ≤ 0
      rw [hC0]; simp⟩⟩)
    (fun q n => if q.1 = 0 then τ q.2 n else 0)
    (fun q n => if q.1 = 0 then v q.2 n else 0)
    hτ'supp (by simp [hτ00]) hv'supp
    (fun q m n hn => by
      by_cases hq : q.1 = 0
      · rw [ite_eq_left hq] at hn
        exact hparity q.2 m n hn
      · rw [ite_eq_right hq] at hn
        exact absurd (DirectSum.zero_apply n) hn)
    a₀
    ⟨DM.zero_mem, (hAu_iff ((0, 0), Finsupp.single a₀ 1)).mpr ⟨D.zero_mem, by
      show -(C (0, Finsupp.single a₀ 1) : ℤ) ≤ 0
      have : (0 : ℤ) ≤ (C (0, Finsupp.single a₀ 1) : ℤ) := Nat.cast_nonneg _
      linarith⟩⟩
    hIn hb
  refine ⟨C, _, hsol, ?_⟩
  intro μ d k m z hne
  have hmem : ((μ, (d, k)), m) ∈ A' := by
    by_contra hnot
    exact hne (familyValue_eq_zero _ _ _ _ _ _
      (fun h => hnot ((familyTwist_mem_K theta A' hA' _).mp h.1)) z)
  exact ⟨hmem.1, (hAu_iff ((d, k), m)).mp hmem.2⟩

end HodgeAtoms
