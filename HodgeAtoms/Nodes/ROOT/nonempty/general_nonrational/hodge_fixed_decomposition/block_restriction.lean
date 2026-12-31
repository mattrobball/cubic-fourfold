module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace HodgeAtoms

/-- A bijective linear map `F : L^J → L^(J_X) × (L^(J_Z))^m` given by matrices, that sends the
vectors supported on `S` to vectors supported on `S_X`, `S_Z`, and only those, restricts to a
bijection `L^S → L^(S_X) × (L^(S_Z))^m` (the block of the matrices on these index sets). -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.block_restriction"]
theorem block_restriction_bijective {L : Type*} [CommRing L] {J JX JZ : Type*}
    [Fintype J] [Fintype JX] [Fintype JZ] [DecidableEq J] [DecidableEq JX] [DecidableEq JZ]
    {m : ℕ} (A : JX → J → L) (B : Fin m → JZ → J → L)
    (S : Finset J) (SX : Finset JX) (SZ : Finset JZ)
    (hbij : Function.Bijective (fun v : J → L =>
      ((fun i => ∑ α, A i α * v α, fun j l => ∑ α, B j l α * v α) :
        (JX → L) × (Fin m → JZ → L))))
    (h₁ : ∀ v : J → L, (∀ α ∉ S, v α = 0) →
      (∀ i ∉ SX, ∑ α, A i α * v α = 0) ∧ ∀ j, ∀ l ∉ SZ, ∑ α, B j l α * v α = 0)
    (h₂ : ∀ v : J → L, (∀ i ∉ SX, ∑ α, A i α * v α = 0) →
      (∀ j, ∀ l ∉ SZ, ∑ α, B j l α * v α = 0) → ∀ α ∉ S, v α = 0) :
    Function.Bijective (fun v : S → L =>
      ((fun i : SX => ∑ α : S, A i α * v α, fun j (l : SZ) => ∑ α : S, B j l α * v α) :
        (SX → L) × (Fin m → SZ → L))) := by
  classical
  -- extension by zero from `S` to `J`
  let ext : (S → L) → J → L := fun v α => if h : α ∈ S then v ⟨α, h⟩ else 0
  have hext_supp : ∀ v α, α ∉ S → ext v α = 0 := fun v α h => dif_neg h
  have hsum : ∀ (f : J → L) (v : S → L), ∑ α, f α * ext v α = ∑ α : S, f α * v α := by
    intro f v
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun α _ hα => by
      simp [ext, hα]), ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp [ext, α.2]
  constructor
  · intro v v' hvv
    simp only [Prod.mk.injEq] at hvv
    obtain ⟨hA, hB⟩ := hvv
    have hF : ∀ w : S → L, ((fun i => ∑ α, A i α * ext w α, fun j l => ∑ α, B j l α * ext w α) :
        (JX → L) × (Fin m → JZ → L)) =
        ((fun i => if h : i ∈ SX then ∑ α : S, A i α * w α else 0,
          fun j l => if h : l ∈ SZ then ∑ α : S, B j l α * w α else 0) :
        (JX → L) × (Fin m → JZ → L)) := by
      intro w
      obtain ⟨h1A, h1B⟩ := h₁ (ext w) (hext_supp w)
      refine Prod.ext (funext fun i => ?_) (funext fun j => funext fun l => ?_)
      · by_cases hi : i ∈ SX
        · simp only [dif_pos hi]; exact hsum _ w
        · simp only [dif_neg hi]; exact h1A i hi
      · by_cases hl : l ∈ SZ
        · simp only [dif_pos hl]; exact hsum _ w
        · simp only [dif_neg hl]; exact h1B j l hl
    have heq : ext v = ext v' := by
      apply hbij.1
      simp only
      rw [hF v, hF v']
      refine Prod.ext (funext fun i => ?_) (funext fun j => funext fun l => ?_)
      · by_cases hi : i ∈ SX
        · simp only [dif_pos hi]; exact congrFun hA ⟨i, hi⟩
        · simp [hi]
      · by_cases hl : l ∈ SZ
        · simp only [dif_pos hl]; exact congrFun (congrFun hB j) ⟨l, hl⟩
        · simp [hl]
    funext α
    have := congrFun heq α
    simpa [ext, α.2] using this
  · rintro ⟨y, w⟩
    obtain ⟨u, hu⟩ := hbij.2 ((fun i => if h : i ∈ SX then y ⟨i, h⟩ else 0,
      fun j l => if h : l ∈ SZ then w j ⟨l, h⟩ else 0) : (JX → L) × (Fin m → JZ → L))
    simp only [Prod.mk.injEq] at hu
    obtain ⟨huA, huB⟩ := hu
    have hsupp : ∀ α ∉ S, u α = 0 := h₂ u
      (fun i hi => by rw [congrFun huA i]; simp [hi])
      (fun j l hl => by rw [congrFun (congrFun huB j) l]; simp [hl])
    have hu_ext : ext (fun α : S => u α) = u := by
      funext α
      by_cases h : α ∈ S
      · simp [ext, h]
      · simp [ext, h, hsupp α h]
    refine ⟨fun α : S => u α, Prod.ext (funext fun i => ?_) (funext fun j => funext fun l => ?_)⟩
    · simp only
      rw [← hsum, hu_ext, congrFun huA i]
      simp [i.2]
    · simp only
      rw [← hsum, hu_ext, congrFun (congrFun huB j) l]
      simp [l.2]

end HodgeAtoms
