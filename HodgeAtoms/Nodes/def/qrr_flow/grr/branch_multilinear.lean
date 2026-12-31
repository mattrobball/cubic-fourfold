module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.Finset.Sort
public import Mathlib.Basic.Complex.Basic
public noncomputable section
namespace HodgeAtoms

theorem qrrFlowGRRMultilinear {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (S : Finset (Fin n)) (x y : V)
    (F : _root_.MultilinearMap (RingHom.id ℂ) (fun _ : Fin (S.card+1) => V) ℂ)
    (G : _root_.MultilinearMap (RingHom.id ℂ) (fun _ : Fin (Sᶜ.card+2) => V) ℂ) :
    ∃ M : _root_.MultilinearMap (RingHom.id ℂ) (fun _ : Fin (n+1) => V) ℂ, ∀ a,
      M a = F (Fin.snoc (α := fun _ => V) (fun i => a (S.orderEmbOfFin rfl i).castSucc) x) *
        G (Fin.cons (α := fun _ => V) y (Fin.snoc (α := fun _ => V)
          (fun i => a (Sᶜ.orderEmbOfFin rfl i).castSucc) (a (Fin.last n)))) := by
  -- Updating the last slot leaves the F-argument unchanged.
  have H1 : ∀ [DecidableEq (Fin (n+1))] (a : Fin (n+1) → V) (w : V),
      Fin.snoc (α := fun _ => V)
        (fun i => Function.update a (Fin.last n) w (S.orderEmbOfFin rfl i).castSucc) x =
      Fin.snoc (α := fun _ => V) (fun i => a (S.orderEmbOfFin rfl i).castSucc) x := by
    intro _ a w
    funext k
    induction k using Fin.lastCases with
    | last => simp only [Fin.snoc_last]
    | cast i =>
      simp only [Fin.snoc_castSucc, Function.update_of_ne (Fin.castSucc_ne_last _)]
  -- Updating the last slot updates G at `(Fin.last _).succ`.
  have H2 : ∀ [DecidableEq (Fin (n+1))] (a : Fin (n+1) → V) (w : V),
      Fin.cons (α := fun _ => V) y (Fin.snoc (α := fun _ => V)
        (fun i => Function.update a (Fin.last n) w (Sᶜ.orderEmbOfFin rfl i).castSucc)
        (Function.update a (Fin.last n) w (Fin.last n))) =
      Function.update (Fin.cons (α := fun _ => V) y (Fin.snoc (α := fun _ => V)
        (fun i => a (Sᶜ.orderEmbOfFin rfl i).castSucc) (a (Fin.last n))))
        (Fin.last Sᶜ.card).succ w := by
    intro _ a w
    funext k
    refine Fin.cases ?_ ?_ k
    · have h0 : (0 : Fin (Sᶜ.card + 2)) ≠ (Fin.last Sᶜ.card).succ := by
        intro h
        have hv := congrArg Fin.val h
        simp at hv
      simp only [Fin.cons_zero, Function.update_of_ne h0]
    · intro i
      induction i using Fin.lastCases with
      | last => simp only [Fin.cons_succ, Fin.snoc_last, Function.update_self]
      | cast j =>
        have hsucc : (Fin.castSucc j).succ ≠ (Fin.last Sᶜ.card).succ :=
          fun h => Fin.castSucc_ne_last j (Fin.succ_inj.mp h)
        rw [Function.update_of_ne hsucc]
        simp only [Fin.cons_succ, Fin.snoc_castSucc,
          Function.update_of_ne (Fin.castSucc_ne_last _)]
  -- Updating a slot from `S` updates F at the corresponding slot.
  have H3 : ∀ [DecidableEq (Fin (n+1))] (a : Fin (n+1) → V) (t : Fin n) (i0 : Fin S.card),
      S.orderEmbOfFin rfl i0 = t → ∀ w : V,
      Fin.snoc (α := fun _ => V)
        (fun i => Function.update a t.castSucc w (S.orderEmbOfFin rfl i).castSucc) x =
      Function.update (Fin.snoc (α := fun _ => V)
        (fun i => a (S.orderEmbOfFin rfl i).castSucc) x) i0.castSucc w := by
    intro _ a t i0 hi0 w
    funext k
    induction k using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last, Function.update_of_ne (Fin.castSucc_ne_last i0).symm]
    | cast i =>
      by_cases hi : i = i0
      · subst hi
        simp only [Fin.snoc_castSucc, hi0, Function.update_self]
      · have h2 : i.castSucc ≠ i0.castSucc :=
          fun h => hi ((Fin.castSucc_injective S.card) h)
        have h1 : (S.orderEmbOfFin rfl i).castSucc ≠ t.castSucc := by
          rw [← hi0]
          exact fun h => hi ((S.orderEmbOfFin rfl).injective ((Fin.castSucc_injective n) h))
        simp only [Fin.snoc_castSucc, Function.update_of_ne h1, Function.update_of_ne h2]
  -- Updating a slot from `S` leaves the G-argument unchanged.
  have H4 : ∀ [DecidableEq (Fin (n+1))] (a : Fin (n+1) → V) (t : Fin n), t ∈ S → ∀ w : V,
      Fin.cons (α := fun _ => V) y (Fin.snoc (α := fun _ => V)
        (fun i => Function.update a t.castSucc w (Sᶜ.orderEmbOfFin rfl i).castSucc)
        (Function.update a t.castSucc w (Fin.last n))) =
      Fin.cons (α := fun _ => V) y (Fin.snoc (α := fun _ => V)
        (fun i => a (Sᶜ.orderEmbOfFin rfl i).castSucc) (a (Fin.last n))) := by
    intro _ a t ht w
    funext k
    refine Fin.cases ?_ ?_ k
    · simp only [Fin.cons_zero]
    · intro i
      induction i using Fin.lastCases with
      | last =>
        simp only [Fin.cons_succ, Fin.snoc_last,
          Function.update_of_ne (Fin.castSucc_ne_last t).symm]
      | cast j =>
        have h1 : (Sᶜ.orderEmbOfFin rfl j).castSucc ≠ t.castSucc :=
          fun h => Finset.mem_compl.mp
            ((Fin.castSucc_injective n h) ▸ Finset.orderEmbOfFin_mem Sᶜ rfl j) ht
        simp only [Fin.cons_succ, Fin.snoc_castSucc, Function.update_of_ne h1]
  -- Updating a slot from `Sᶜ` leaves the F-argument unchanged.
  have H5 : ∀ [DecidableEq (Fin (n+1))] (a : Fin (n+1) → V) (t : Fin n), t ∈ Sᶜ → ∀ w : V,
      Fin.snoc (α := fun _ => V)
        (fun i => Function.update a t.castSucc w (S.orderEmbOfFin rfl i).castSucc) x =
      Fin.snoc (α := fun _ => V) (fun i => a (S.orderEmbOfFin rfl i).castSucc) x := by
    intro _ a t ht w
    funext k
    induction k using Fin.lastCases with
    | last => simp only [Fin.snoc_last]
    | cast i =>
      have h1 : (S.orderEmbOfFin rfl i).castSucc ≠ t.castSucc :=
        fun h => Finset.mem_compl.mp ht
          ((Fin.castSucc_injective n h) ▸ Finset.orderEmbOfFin_mem S rfl i)
      simp only [Fin.snoc_castSucc, Function.update_of_ne h1]
  -- Updating a slot from `Sᶜ` updates G at the corresponding slot.
  have H6 : ∀ [DecidableEq (Fin (n+1))] (a : Fin (n+1) → V) (t : Fin n) (i0 : Fin Sᶜ.card),
      Sᶜ.orderEmbOfFin rfl i0 = t → ∀ w : V,
      Fin.cons (α := fun _ => V) y (Fin.snoc (α := fun _ => V)
        (fun i => Function.update a t.castSucc w (Sᶜ.orderEmbOfFin rfl i).castSucc)
        (Function.update a t.castSucc w (Fin.last n))) =
      Function.update (Fin.cons (α := fun _ => V) y (Fin.snoc (α := fun _ => V)
        (fun i => a (Sᶜ.orderEmbOfFin rfl i).castSucc) (a (Fin.last n))))
        (i0.castSucc).succ w := by
    intro _ a t i0 hi0 w
    funext k
    refine Fin.cases ?_ ?_ k
    · have h0 : (0 : Fin (Sᶜ.card + 2)) ≠ (i0.castSucc).succ := by
        intro h
        have hv := congrArg Fin.val h
        simp at hv
      simp only [Fin.cons_zero, Function.update_of_ne h0]
    · intro i
      induction i using Fin.lastCases with
      | last =>
        have hsucc : (Fin.last Sᶜ.card).succ ≠ (i0.castSucc).succ :=
          fun h => Fin.castSucc_ne_last i0 (Fin.succ_inj.mp h).symm
        simp only [Fin.cons_succ, Fin.snoc_last,
          Function.update_of_ne (Fin.castSucc_ne_last t).symm,
          Function.update_of_ne hsucc]
      | cast j =>
        by_cases hj : j = i0
        · subst hj
          simp only [Fin.cons_succ, Fin.snoc_castSucc, hi0, Function.update_self]
        · have hsucc : (Fin.castSucc j).succ ≠ (i0.castSucc).succ :=
            fun h => hj ((Fin.castSucc_injective _) (Fin.succ_inj.mp h))
          have h1 : (Sᶜ.orderEmbOfFin rfl j).castSucc ≠ t.castSucc := by
            rw [← hi0]
            exact fun h => hj ((Sᶜ.orderEmbOfFin rfl).injective
              ((Fin.castSucc_injective n) h))
          rw [Function.update_of_ne hsucc]
          simp only [Fin.cons_succ, Fin.snoc_castSucc, Function.update_of_ne h1]
  refine ⟨⟨fun a => F (Fin.snoc (α := fun _ => V)
        (fun i => a (S.orderEmbOfFin rfl i).castSucc) x) *
      G (Fin.cons (α := fun _ => V) y (Fin.snoc (α := fun _ => V)
        (fun i => a (Sᶜ.orderEmbOfFin rfl i).castSucc) (a (Fin.last n)))), ?_, ?_⟩,
    fun a => rfl⟩
  · intro _ m j u v
    induction j using Fin.lastCases with
    | last =>
      rw [H1 m (u + v), H2 m (u + v), H1 m u, H2 m u, H1 m v, H2 m v,
        G.map_update_add, mul_add]
    | cast t =>
      by_cases ht : t ∈ S
      · have htmem : t ∈ Set.range (S.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_coe.mpr ht
        obtain ⟨i0, hi0⟩ := htmem
        rw [H3 m t i0 hi0 (u + v), H3 m t i0 hi0 u, H3 m t i0 hi0 v,
          H4 m t ht (u + v), H4 m t ht u, H4 m t ht v, F.map_update_add, add_mul]
      · have ht' : t ∈ Sᶜ := Finset.mem_compl.mpr ht
        have htmem : t ∈ Set.range (Sᶜ.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_coe.mpr ht'
        obtain ⟨i0, hi0⟩ := htmem
        rw [H5 m t ht' (u + v), H5 m t ht' u, H5 m t ht' v,
          H6 m t i0 hi0 (u + v), H6 m t i0 hi0 u, H6 m t i0 hi0 v,
          G.map_update_add, mul_add]
  · intro _ m j c u
    induction j using Fin.lastCases with
    | last =>
      rw [H1 m (c • u), H2 m (c • u), H1 m u, H2 m u, G.map_update_smul]
      simp only [RingHom.id_apply, smul_eq_mul]
      exact mul_left_comm _ _ _
    | cast t =>
      by_cases ht : t ∈ S
      · have htmem : t ∈ Set.range (S.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_coe.mpr ht
        obtain ⟨i0, hi0⟩ := htmem
        rw [H3 m t i0 hi0 (c • u), H3 m t i0 hi0 u, H4 m t ht (c • u), H4 m t ht u,
          F.map_update_smul]
        simp only [RingHom.id_apply, smul_eq_mul]
        exact mul_assoc _ _ _
      · have ht' : t ∈ Sᶜ := Finset.mem_compl.mpr ht
        have htmem : t ∈ Set.range (Sᶜ.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_coe.mpr ht'
        obtain ⟨i0, hi0⟩ := htmem
        rw [H5 m t ht' (c • u), H5 m t ht' u, H6 m t i0 hi0 (c • u), H6 m t i0 hi0 u,
          G.map_update_smul]
        simp only [RingHom.id_apply, smul_eq_mul]
        exact mul_left_comm _ _ _
end HodgeAtoms
