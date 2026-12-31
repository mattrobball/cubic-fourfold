module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Algebra.Order.Antidiag.Prod
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.LinearAlgebra.DirectSum.Finite

public section

open scoped DirectSum

namespace HodgeAtoms

/-- Abstract orthogonality criterion for membership in an arbitrary summand `D p q` of a graded
module over a commutative ring with a left-nondegenerate degree-`2d` bilinear pairing. -/
@[blueprint "graded_pairing_mem_of_orthogonality"]
theorem gradedPairing_mem_of_orthogonality
    {K : Type*} [CommRing K]
    {H : ℕ → Type*} [∀ n, AddCommGroup (H n)] [∀ n, Module K (H n)]
    (B : LinearMap.BilinMap K (DirectSum ℕ H) K)
    (d p q m : ℕ) (hpq : p + q = m) (hm : m ≤ 2 * d)
    (D : ∀ r s : ℕ, Submodule K (H (r + s)))
    (hB_nondeg : B.SeparatingLeft)
    (hB_deg : ∀ (a b : ℕ) (x : H a) (y : H b), a + b ≠ 2 * d →
      B (DirectSum.lof K ℕ H a x) (DirectSum.lof K ℕ H b y) = 0)
    (hOrth : ∀ (a b r s : ℕ) (x : H (a + b)) (y : H (r + s)),
      x ∈ D a b → y ∈ D r s → ((a : ℤ) - (b : ℤ)) + ((r : ℤ) - (s : ℤ)) ≠ 0 →
      B (DirectSum.lof K ℕ H (a + b) x) (DirectSum.lof K ℕ H (r + s) y) = 0)
    (hHD_m : DirectSum.IsInternal
      (fun i : ↥(Finset.antidiagonal m) =>
        (Finset.mem_antidiagonal.mp i.property) ▸ D i.1.1 i.1.2))
    (hHD_c : DirectSum.IsInternal
      (fun i : ↥(Finset.antidiagonal (2 * d - m)) =>
        (Finset.mem_antidiagonal.mp i.property) ▸ D i.1.1 i.1.2))
    (α : H m)
    (hpair : ∀ (r s : ℕ), r + s = 2 * d - m →
      ((p : ℤ) - (q : ℤ)) + ((r : ℤ) - (s : ℤ)) ≠ 0 →
      ∀ y ∈ D r s, B (DirectSum.lof K ℕ H m α) (DirectSum.lof K ℕ H (r + s) y) = 0) :
    α ∈ hpq ▸ D p q := by
  classical
  let mc := 2 * d - m
  have htop_c : (⨆ j : ↥(Finset.antidiagonal mc),
        (Finset.mem_antidiagonal.mp j.property) ▸ D j.1.1 j.1.2) = ⊤ :=
    DirectSum.IsInternal.submodule_iSup_eq_top hHD_c
  have hcast_orth : ∀ (a₁ b₁ r₁ s₁ : ℕ) (hab₁ : a₁ + b₁ = m)
      (hrs₁ : r₁ + s₁ = mc) (x₁ : H m) (y₁ : H mc),
      x₁ ∈ hab₁ ▸ D a₁ b₁ → y₁ ∈ hrs₁ ▸ D r₁ s₁ →
      ((a₁ : ℤ) - (b₁ : ℤ)) + ((r₁ : ℤ) - (s₁ : ℤ)) ≠ 0 →
      B (DirectSum.lof K ℕ H m x₁) (DirectSum.lof K ℕ H mc y₁) = 0 := by
    intro a₁ b₁ r₁ s₁ hab₁ hrs₁
    have hgen : ∀ (m₁ m₂ : ℕ) (hm₁ : a₁ + b₁ = m₁) (hm₂ : r₁ + s₁ = m₂)
        (x₁ : H m₁) (y₁ : H m₂),
        x₁ ∈ hm₁ ▸ D a₁ b₁ → y₁ ∈ hm₂ ▸ D r₁ s₁ →
        ((a₁ : ℤ) - (b₁ : ℤ)) + ((r₁ : ℤ) - (s₁ : ℤ)) ≠ 0 →
        B (DirectSum.lof K ℕ H m₁ x₁) (DirectSum.lof K ℕ H m₂ y₁) = 0 := by
      rintro _ _ rfl rfl x₁ y₁ hx₁ hy₁ hne
      exact hOrth a₁ b₁ r₁ s₁ x₁ y₁ hx₁ hy₁ hne
    exact hgen m mc hab₁ hrs₁
  obtain ⟨c, hc⟩ := hHD_m.2 α
  have hα_sum : α = ∑ i : ↥(Finset.antidiagonal m), (c i : H m) := by
    let S : ↥(Finset.antidiagonal m) → Submodule K (H m) :=
      fun i => (Finset.mem_antidiagonal.mp i.property) ▸ D i.1.1 i.1.2
    rw [← hc]
    calc DirectSum.coeAddMonoidHom S c
        = DirectSum.coeAddMonoidHom S (∑ i : ↥(Finset.antidiagonal m),
            DirectSum.of (fun j => ↥(S j)) i (c i)) := by rw [DirectSum.sum_univ_of]
      _ = ∑ i : ↥(Finset.antidiagonal m),
            DirectSum.coeAddMonoidHom S (DirectSum.of (fun j => ↥(S j)) i (c i)) := map_sum _ _ _
      _ = ∑ i : ↥(Finset.antidiagonal m), (c i : H m) :=
            Finset.sum_congr rfl fun i _ => DirectSum.coeAddMonoidHom_of S i (c i)
  let mid : ↥(Finset.antidiagonal m) := ⟨(p, q), Finset.mem_antidiagonal.mpr hpq⟩
  let mp : H m := (c mid : H m)
  let s : H m := ∑ i ∈ Finset.univ.erase mid, (c i : H m)
  have hm_mem : mp ∈ hpq ▸ D p q := (c mid).2
  have hα_split : α = mp + s := by
    rw [hα_sum]
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ mid)).symm
  have hz0 : s = 0 := by
    have hpair_zero : ∀ w : DirectSum ℕ H, B (DirectSum.lof K ℕ H m s) w = 0 := by
      intro w
      induction w using DirectSum.induction_on with
      | zero => simp
      | add w₁ w₂ hw₁ hw₂ => simp [hw₁, hw₂]
      | of n y =>
        rw [← DirectSum.lof_eq_of K]
        by_cases hn : m + n = 2 * d
        · have hnc : n = mc := by omega
          subst hnc
          have hy_mem : y ∈ ⨆ j : ↥(Finset.antidiagonal mc),
              (Finset.mem_antidiagonal.mp j.property) ▸ D j.1.1 j.1.2 := by
            rw [htop_c]; trivial
          have hle : (⨆ j : ↥(Finset.antidiagonal mc),
              (Finset.mem_antidiagonal.mp j.property) ▸ D j.1.1 j.1.2) ≤
              LinearMap.ker ((B (DirectSum.lof K ℕ H m s)).comp (DirectSum.lof K ℕ H mc)) := by
            refine iSup_le fun j => ?_
            rcases j with ⟨⟨r', s'⟩, hrs'⟩
            have hrs'_eq : r' + s' = mc := Finset.mem_antidiagonal.mp hrs'
            intro y' hy'
            simp only [LinearMap.mem_ker, LinearMap.comp_apply]
            by_cases hmid' : ((p : ℤ) - (q : ℤ)) + ((r' : ℤ) - (s' : ℤ)) = 0
            · have hs_def : s = ∑ i ∈ Finset.univ.erase mid, (c i : H m) := rfl
              rw [hs_def, map_sum, map_sum, LinearMap.sum_apply]
              refine Finset.sum_eq_zero fun i hi => ?_
              rcases i with ⟨⟨a, b⟩, hab⟩
              have hab' : a + b = m := Finset.mem_antidiagonal.mp hab
              have hne_mid : (⟨(a, b), hab⟩ : ↥(Finset.antidiagonal m)) ≠ mid :=
                (Finset.mem_erase.mp hi).1
              have hab_ne : a ≠ p := by
                intro h; apply hne_mid
                apply Subtype.ext; ext <;> dsimp [mid] <;> omega
              exact hcast_orth a b r' s' hab' hrs'_eq _ y'
                (c ⟨(a, b), hab⟩).2 hy' (by omega)
            · have hα_y : B (DirectSum.lof K ℕ H m α) (DirectSum.lof K ℕ H mc y') = 0 := by
                have hgen : ∀ (m' : ℕ) (hm' : r' + s' = m') (y₀ : H m'),
                    y₀ ∈ hm' ▸ D r' s' →
                    B (DirectSum.lof K ℕ H m α) (DirectSum.lof K ℕ H m' y₀) = 0 := by
                  rintro _ rfl y₀ hy₀
                  exact hpair r' s' hrs'_eq hmid' y₀ hy₀
                exact hgen mc hrs'_eq y' hy'
              have hm_y : B (DirectSum.lof K ℕ H m mp) (DirectSum.lof K ℕ H mc y') = 0 :=
                hcast_orth p q r' s' hpq hrs'_eq mp y' hm_mem hy' hmid'
              have hα_split_y : B (DirectSum.lof K ℕ H m α) (DirectSum.lof K ℕ H mc y') =
                  B (DirectSum.lof K ℕ H m mp) (DirectSum.lof K ℕ H mc y') +
                    B (DirectSum.lof K ℕ H m s) (DirectSum.lof K ℕ H mc y') := by
                rw [hα_split, map_add, map_add, LinearMap.add_apply]
              rw [hα_y, hm_y, zero_add] at hα_split_y
              exact hα_split_y.symm
          exact hle hy_mem
        · exact hB_deg m n _ y hn
    have hlof_zero := hB_nondeg _ hpair_zero
    have hcomp := congrArg (DirectSum.component K ℕ H m) hlof_zero
    simpa only [DirectSum.component.lof_self, map_zero] using hcomp
  rw [hα_split, hz0, add_zero]
  exact hm_mem

end HodgeAtoms
