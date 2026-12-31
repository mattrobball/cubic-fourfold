module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.binomial_kernel
import Mathlib.Tactic
public section
namespace HodgeAtoms
open scoped Classical
/-- A ray convolution after binomial translation of a family independent of
the ray coordinate reduces to an ordinary finite convolution. -/
theorem TwistKernel.binomial_face {G H : Type*} [AddCancelCommMonoid G]
    [AddCommGroup H] [Module ℂ H] {T : TwistData G}
    (s : G) (σ : G →+ ℕ) (hσ : σ s = 1)
    (hs : s ∈ T.K) (hr : ∀ (i : ℕ) g, T.sgn g (i • s) = 1)
    (κ : G →+ ℤ) (Φ : TwistKernel T T)
    (hker : ∀ p q, Φ.ker p q = if p + (σ q - σ p) • s = q then
        ((Ring.choose (κ p) (σ q - σ p) : ℤ) : ℂ) else 0)
    (hsrc : ∀ q, Φ.src q = (T.anti q).image Prod.fst)
    (F : G → H) (hF : ∀ q, σ q ≠ 0 → F q = 0)
    (η : TwistSeries T) (a : ℕ → ℂ)
    (hη : ∀ g, η.coeff g = if g = σ g • s then a (σ g) else 0)
    (p : G) (hp : p ∈ T.K) (hp0 : σ p = 0) (i : ℕ) :
    ∑ x ∈ T.anti (p + i • s), (T.sgn x.1 x.2 * η.coeff x.2) •
       ∑ q ∈ Φ.src x.1, Φ.ker q x.1 • F q =
    ∑ k ∈ Finset.range (i+1),
      (((Ring.choose (κ p) (i-k) : ℤ) : ℂ) * a k) • F p := by
  let e (k : ℕ) := (p + (i-k) • s,k • s)
  have h (k : ℕ) : σ (k • s) = k := by rw [map_nsmul,hσ,smul_eq_mul,mul_one]
  have he (k : ℕ) (hk : k ∈ Finset.range (i+1)) :
      (e k).1 + (e k).2 = p + i • s := by
    simp only [e,add_assoc,← add_nsmul,Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
  have hinj : Function.Injective e :=
    Function.LeftInverse.injective (g := fun x : G × G => σ x.2) h
  have hsub : (Finset.range (i+1)).image e ⊆ T.anti (p + i • s) := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
    exact (T.mem_anti _ _).mpr ⟨T.K.add_mem hp (T.K.nsmul_mem hs _),T.K.nsmul_mem hs _,he k hk⟩
  rw [← Finset.sum_subset hsub,Finset.sum_image hinj.injOn]
  · apply Finset.sum_congr rfl
    intro k _
    dsimp only [e]
    rw [hr,one_mul,hη,h,ite_eq_left rfl,Finset.sum_eq_single p]
    · rw [hker,map_add,hp0,h,zero_add,Nat.sub_zero,ite_eq_left rfl,smul_smul,mul_comm]
    · intro q _ hq
      by_cases hz : σ q = 0
      · rw [hker,map_add,hp0,h,hz,zero_add,Nat.sub_zero,
          ite_eq_right (fun heq => hq (add_right_cancel heq)),zero_smul]
      · rw [hF q hz,smul_zero]
    · intro hn
      apply (hn _).elim
      rw [hsrc]
      exact Finset.mem_image.mpr ⟨(p,(i-k) • s),(T.mem_anti _ _).mpr
        ⟨hp,T.K.nsmul_mem hs _,rfl⟩,rfl⟩
  · intro x hx hn
    rw [hη]
    split
    · rename_i hx2
      exfalso
      have hsum := (T.mem_anti _ _ |>.mp hx).2.2
      have hi := congrArg σ hsum
      rw [map_add,map_add,hp0,h] at hi
      have hk : σ x.2 ∈ Finset.range (i+1) := Finset.mem_range.mpr (by omega)
      apply hn
      refine Finset.mem_image.mpr ⟨σ x.2,hk,Prod.ext ?_ hx2.symm⟩
      apply add_right_cancel (b := x.2)
      exact (show (e (σ x.2)).1 + x.2 = p + i • s by
        exact (congrArg ((e (σ x.2)).1 + ·) hx2).trans (he _ hk)).trans hsum.symm
    · rw [mul_zero,zero_smul]
end HodgeAtoms
