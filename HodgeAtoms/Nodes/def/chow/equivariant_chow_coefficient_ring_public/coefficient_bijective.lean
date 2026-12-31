module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Finsupp.Span
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi

public noncomputable section

open CategoryTheory
open scoped DirectSum Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v

/-- A graded comparison is bijective if its homogeneous polynomials give unique
representatives on a degree-zero class and that class detects homogeneous operations. -/
theorem equivariantChow_bijective_of_fundamentalClass
    {k : Type u} [Field k] {r : ℕ} (P : AffineEquivariantDMStack k r)
    {M : Type v} [AddCommGroup M] [Module ℚ M]
    (φ : SymmetricAlgebra ℚ M →ₐ[ℚ] equivariantOperationalChowRing P)
    (z : EquivariantChowGroup P 0)
    (hdeg : ∀ p : ℕ, ∀ F ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ M p,
      (φ F).val ∈ EquivariantOperationalChowClass P (p : ℤ))
    (hgen : ∀ i : ℤ, ∀ x : EquivariantChowGroup P i,
      (0 < i → x = 0) ∧
      (i ≤ 0 → ∃ F ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ M (-i).toNat,
        equivariantChowOperatorAt (φ F).val P (𝟙 _)
          (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup P j) 0 z) =
        DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup P j) i x))
    (hind : ∀ p : ℕ, ∀ F ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ M p,
      equivariantChowOperatorAt (φ F).val P (𝟙 _)
        (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup P j) 0 z) = 0 → F = 0)
    (hdet : ∀ p : ℤ, ∀ c : EquivariantOperationalChowClass P p,
      equivariantChowOperatorAt c.val P (𝟙 _)
        (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup P j) 0 z) = 0 → c = 0) :
    Function.Bijective φ := by
  classical
  let inc := DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup P j)
  let a : EquivariantChowTest P := ⟨P, 𝟙 _⟩
  let ev : EquivariantChowOperators P →ₗ[ℚ] (⨁ j : ℤ, EquivariantChowGroup P j) :=
    (LinearMap.applyₗ (inc 0 z)).comp (LinearMap.proj a)
  let ψ := (equivariantOperationalChowRing P).val.comp φ
  have piece (p : ℤ) (c : EquivariantChowOperators P)
      (hc : c ∈ EquivariantOperationalChowClass P p) :
      ∃ y : EquivariantChowGroup P (-p), ev c = inc (-p) y := by
    have hm := Submodule.mem_pi.mp (Submodule.mem_inf.mp hc).2 a (Set.mem_univ a)
    have hx : inc 0 z ∈ LinearMap.range (inc 0) := ⟨z, rfl⟩
    have hy : ev c ∈ LinearMap.range (inc (0 + -p)) :=
      (LinearMap.mem_homogeneousSubmodule.mp hm).map_mem hx
    rw [zero_add] at hy
    obtain ⟨y, h⟩ := hy
    exact ⟨y, h.symm⟩
  constructor
  · rw [injective_iff_map_eq_zero φ]
    intro F hF
    let H := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ M
    have htop : F ∈ ⨆ n, H n := by
      rw [show (⨆ n, H n) = ⊤ from
        TauCeti.SymmetricAlgebra.iSup_homogeneousSubmodule_eq_top ℚ M]
      exact Submodule.mem_top
    obtain ⟨s, hs⟩ := Submodule.exists_finset_of_mem_iSup H htop
    obtain ⟨f, hf⟩ := (Submodule.mem_iSup_finset_iff_exists_sum H F).mp hs
    have hz : ψ F = 0 := congrArg (equivariantOperationalChowRing P).val hF
    rw [← hf, map_sum] at hz
    have hsum := congrArg ev hz
    rw [map_sum, map_zero] at hsum
    rw [← hf]
    apply Finset.sum_eq_zero
    intro d hd
    apply hind d _ (f d).2
    change ev (ψ (f d)) = 0
    have hpart (n : ℕ) := piece n (ψ (f n)) (hdeg n _ (f n).2)
    have hcomp := congrArg (DirectSum.component ℚ ℤ
      (fun j => EquivariantChowGroup P j) (-(d : ℤ))) hsum
    rw [map_sum, map_zero, Finset.sum_eq_single_of_mem d hd] at hcomp
    · obtain ⟨y, hy⟩ := hpart d
      rw [hy] at hcomp ⊢
      unfold inc at hcomp
      rw [DirectSum.component.of, dite_eq_left rfl] at hcomp
      change y = 0 at hcomp
      rw [hcomp, map_zero]
    · intro b _ hbd
      obtain ⟨y, hy⟩ := hpart b
      rw [hy]
      unfold inc
      rw [DirectSum.component.of, dite_eq_right (show -(b : ℤ) ≠ -(d : ℤ) by omega)]
  · have hr : equivariantOperationalChowRing P ≤ ψ.range := by
      apply Algebra.adjoin_le
      intro c hc
      obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hc
      obtain ⟨y, hy⟩ := piece p c hp
      by_cases h : 0 ≤ p
      · obtain ⟨F, hF, he⟩ := (hgen (-p) y).2 (by omega)
        rw [neg_neg] at hF
        have hm := hdeg _ F hF
        rw [Int.toNat_of_nonneg h] at hm
        have he' : ev (ψ F) = inc (-p) y := he
        have hdiff : ψ F - c ∈ EquivariantOperationalChowClass P p :=
          sub_mem hm hp
        have hzero := hdet p ⟨_, hdiff⟩ (by
          change ev (ψ F - c) = 0
          rw [map_sub, he', hy, sub_self])
        exact (AlgHom.mem_range ψ).mpr ⟨F, sub_eq_zero.mp
          (show ψ F - c = 0 from congrArg Subtype.val hzero)⟩
      · have hzero := hdet p ⟨c, hp⟩ (by
          change ev c = 0
          rw [hy, (hgen (-p) y).1 (by omega), map_zero])
        rw [show c = 0 from congrArg Subtype.val hzero]
        exact zero_mem _
    intro c
    obtain ⟨F, hF⟩ := (AlgHom.mem_range ψ).mp (hr c.2)
    exact ⟨F, Subtype.ext hF⟩

end HodgeAtoms.Stack
