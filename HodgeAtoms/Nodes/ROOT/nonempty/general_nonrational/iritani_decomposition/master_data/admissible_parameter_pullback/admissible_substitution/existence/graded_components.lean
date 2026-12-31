module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import TauCeti.LinearAlgebra.Submodule.CompleteFiltration

public section

open scoped DirectSum

namespace HodgeAtoms

variable {A : Type*} [AddCommGroup A] [Module ℂ A] {G : ℤ × ZMod 2 → Submodule ℂ A}
  {L : ℤ → Type*} [∀ w, AddCommGroup (L w)] [∀ w, Module ℂ (L w)] (c : ∀ w, A →ₗ[ℂ] L w)

/-- A family of degree components that vanishes on the pieces of other degrees sees only the
two parity parts of its own degree. -/
theorem degreeComponent_eq_parts [DirectSum.Decomposition G]
    (hc : ∀ (i : ℤ × ZMod 2) (x : A), x ∈ G i → ∀ u, u ≠ i.1 → c u x = 0) (u : ℤ) (x : A) :
    c u x = c u (DirectSum.decompose G x (u, 0) : A) + c u (DirectSum.decompose G x (u, 1) : A) := by
  have h2 : ∀ q : ZMod 2, q = 0 ∨ q = 1 := by decide
  induction x using DirectSum.Decomposition.inductionOn G with
  | zero => simp
  | @homogeneous i m =>
    obtain ⟨v, p⟩ := i
    by_cases hv : v = u
    · subst hv
      rcases h2 p with rfl | rfl
      · rw [DirectSum.decompose_of_mem_same G m.2,
          DirectSum.decompose_of_mem_ne G m.2 (by simp), map_zero, add_zero]
      · rw [DirectSum.decompose_of_mem_same G m.2,
          DirectSum.decompose_of_mem_ne G m.2 (by simp), map_zero, zero_add]
    · rw [DirectSum.decompose_of_mem_ne G m.2 (fun h => hv (congrArg Prod.fst h)),
        DirectSum.decompose_of_mem_ne G m.2 (fun h => hv (congrArg Prod.fst h)),
        map_zero, add_zero, hc (v, p) m m.2 u (Ne.symm hv)]
  | add x y hx hy =>
    rw [map_add, hx, hy, DirectSum.decompose_add]
    simp only [DirectSum.add_apply, Submodule.coe_add, map_add]
    abel

/-- When the degree components detect zero, an element all of whose components outside degree
`w` vanish is a sum of elements of the two pieces of degree `w`. -/
theorem mem_degreePiece_of_components [DirectSum.Decomposition G]
    (hc : ∀ (i : ℤ × ZMod 2) (x : A), x ∈ G i → ∀ u, u ≠ i.1 → c u x = 0)
    (hinj : ∀ x : A, (∀ u, c u x = 0) → x = 0) (w : ℤ) (x : A)
    (hx : ∀ u, u ≠ w → c u x = 0) : x ∈ ⨆ p : ZMod 2, G (w, p) := by
  have hxw : x = (DirectSum.decompose G x (w, 0) : A) + (DirectSum.decompose G x (w, 1) : A) := by
    rw [← sub_eq_zero]
    refine hinj _ fun u => ?_
    by_cases hu : u = w
    · subst hu
      rw [map_sub, map_add, ← degreeComponent_eq_parts c hc, sub_self]
    · rw [map_sub, map_add, hx u hu, hc (w, 0) _ (SetLike.coe_mem _) u hu,
        hc (w, 1) _ (SetLike.coe_mem _) u hu, add_zero, sub_zero]
  rw [hxw]
  exact add_mem (Submodule.mem_iSup_of_mem 0 (SetLike.coe_mem _))
    (Submodule.mem_iSup_of_mem 1 (SetLike.coe_mem _))

/-- The degree-`w` part inherits completeness from the target of its degree component, when that
component maps it onto the target and the filtration is read off from the components. -/
theorem isCompleteFiltration_degreePiece [DirectSum.Decomposition G]
    (hc : ∀ (i : ℤ × ZMod 2) (x : A), x ∈ G i → ∀ u, u ≠ i.1 → c u x = 0)
    (hinj : ∀ x : A, (∀ u, c u x = 0) → x = 0)
    (hsurj : ∀ (w : ℤ) (l : L w), ∃ x : A, c w x = l ∧ ∀ u, u ≠ w → c u x = 0)
    (Φ : ∀ w, ℕ → Submodule ℂ (L w)) (hΦ : ∀ w, TauCeti.IsCompleteFiltration (Φ w))
    (F : ℕ → Submodule ℂ A) (hF : ∀ n x, x ∈ F n ↔ ∀ u, c u x ∈ Φ u n) (w : ℤ) :
    TauCeti.IsCompleteFiltration fun n =>
      (F n).comap (⨆ p : ZMod 2, G (w, p)).subtype := by
  have hzero : ∀ x ∈ ⨆ p : ZMod 2, G (w, p), ∀ u, u ≠ w → c u x = 0 := by
    intro x hx u hu
    have hle : (⨆ p : ZMod 2, G (w, p)) ≤ LinearMap.ker (c u) :=
      iSup_le fun p y hy => hc (w, p) y hy u hu
    exact hle hx
  let f : (⨆ p : ZMod 2, G (w, p) : Submodule ℂ A) →ₗ[ℂ] L w :=
    (c w).comp (⨆ p : ZMod 2, G (w, p)).subtype
  have hf : Function.Bijective f := by
    constructor
    · refine (injective_iff_map_eq_zero f).mpr fun x hx => Subtype.ext (hinj _ fun u => ?_)
      by_cases hu : u = w
      · subst hu; exact hx
      · exact hzero _ x.2 u hu
    · intro l
      obtain ⟨x, hx, hx0⟩ := hsurj w l
      exact ⟨⟨x, mem_degreePiece_of_components c hc hinj w x hx0⟩, hx⟩
  have h := (hΦ w).comap_linearEquiv (LinearEquiv.ofBijective f hf)
  have heq : (fun n => (F n).comap (⨆ p : ZMod 2, G (w, p)).subtype) =
      fun n => (Φ w n).comap (LinearEquiv.ofBijective f hf : _ →ₗ[ℂ] L w) := by
    funext n
    ext x
    rw [Submodule.mem_comap, Submodule.mem_comap, hF]
    constructor
    · intro hx
      exact hx w
    · intro hx u
      by_cases hu : u = w
      · subst hu; exact hx
      · have h0 : c u ((⨆ p : ZMod 2, G (w, p)).subtype x) = 0 := hzero _ x.2 u hu
        rw [h0]
        exact zero_mem _
  rw [heq]
  exact h

/-- If each bigraded piece lies in the parity piece of its parity, an element of parity `p` is a
sum of bihomogeneous elements of parity `p`. -/
theorem mem_iSup_of_mem_parity [DirectSum.Decomposition G] {P : ZMod 2 → Submodule ℂ A}
    [DirectSum.Decomposition P] (hle : ∀ (w : ℤ) (p : ZMod 2), G (w, p) ≤ P p) (p : ZMod 2)
    (x : A) (hx : x ∈ P p) : x ∈ ⨆ w : ℤ, G (w, p) := by
  have key : ∀ y : A, (DirectSum.decompose P y p : A) ∈ ⨆ w : ℤ, G (w, p) := by
    intro y
    induction y using DirectSum.Decomposition.inductionOn G with
    | zero => simp
    | @homogeneous i m =>
      obtain ⟨v, q⟩ := i
      by_cases hq : q = p
      · subst hq
        rw [DirectSum.decompose_of_mem_same P (hle v q m.2)]
        exact Submodule.mem_iSup_of_mem v m.2
      · rw [DirectSum.decompose_of_mem_ne P (hle v q m.2) hq]
        exact zero_mem _
    | add y z hy hz =>
      rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
      exact add_mem hy hz
  rw [← DirectSum.decompose_of_mem_same P hx]
  exact key x

/-- Two complementary projections preserving a submodule: if the sum of an element of each range
lies in the submodule, so does each of them. -/
theorem parity_part_mem {N : Type*} [AddCommGroup N] [Module ℂ N] (π : ZMod 2 → N →ₗ[ℂ] N)
    (par : ZMod 2 → Submodule ℂ N)
    (hidem : ∀ (p q : ZMod 2) (x : N), π p (π q x) = if p = q then π p x else 0)
    (hmem : ∀ (p : ZMod 2) (x : N), x ∈ par p ↔ π p x = x) (J : AddSubgroup N)
    (hJ : ∀ (p : ZMod 2) (x : N), x ∈ J → π p x ∈ J) (g : ZMod 2 → N)
    (hg : ∀ p, g p ∈ par p) (hsum : g 0 + g 1 ∈ J) (p : ZMod 2) : g p ∈ J := by
  have h2 : ∀ q : ZMod 2, q = 0 ∨ q = 1 := by decide
  have hfix : ∀ q, π q (g q) = g q := fun q => (hmem q _).mp (hg q)
  have hoff : ∀ q s : ZMod 2, q ≠ s → π q (g s) = 0 := by
    intro q s hqs
    rw [← hfix s, hidem, ite_eq_right hqs]
  have h := hJ p _ hsum
  rw [map_add] at h
  rcases h2 p with rfl | rfl
  · rwa [hfix, hoff 0 1 (by decide), add_zero] at h
  · rwa [hfix, hoff 1 0 (by decide), zero_add] at h

end HodgeAtoms
