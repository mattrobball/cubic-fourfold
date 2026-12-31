module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finsupp.Order
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.cone_existence
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Algebra.Module.LinearMap.Basic

public section
open scoped DirectSum
namespace HodgeAtoms

/-- The exponents above a superadditive pole bound form a cone in which every exponent has only
finitely many decompositions. -/
theorem exists_poleCone {Λ J : Type} [AddCommGroup Λ] (QW : AddSubmonoid Λ) (wt : ↥QW →+ ℝ)
    (hwtpos : ∀ q, q ≠ 0 → 0 < wt q) (hwtfin : ∀ B : ℝ, {q | wt q < B}.Finite)
    (bound : Λ → (J →₀ ℕ) → ℕ) (hb0 : bound 0 0 = 0)
    (hsup : ∀ l ∈ QW, ∀ l' ∈ QW, ∀ m m',
      bound l m + bound l' m' ≤ bound (l + l') (m + m')) :
    ∃ A : AddSubmonoid ((Λ × ℤ) × (J →₀ ℕ)),
      (∀ x, x ∈ A ↔ x.1.1 ∈ QW ∧ -(bound x.1.1 x.2 : ℤ) ≤ x.1.2) ∧
      ∀ x ∈ A, {fs : List ((Λ × ℤ) × (J →₀ ℕ)) |
        (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite := by
  let A : AddSubmonoid ((Λ × ℤ) × (J →₀ ℕ)) :=
    { carrier := {x | x.1.1 ∈ QW ∧ -(bound x.1.1 x.2 : ℤ) ≤ x.1.2}
      zero_mem' := ⟨QW.zero_mem, by
        show -(bound 0 0 : ℤ) ≤ 0
        rw [hb0]; exact le_rfl⟩
      add_mem' := by
        rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
        refine ⟨QW.add_mem hx hy, ?_⟩
        have h1 := hsup _ hx _ hy x.2 y.2
        show -(bound (x.1.1 + y.1.1) (x.2 + y.2) : ℤ) ≤ x.1.2 + y.1.2
        omega }
  have h1 : ∀ x ∈ (⊤ : AddSubmonoid ↥QW), {fs : List ↥QW |
      (∀ y ∈ fs, y ∈ (⊤ : AddSubmonoid ↥QW) ∧ y ≠ 0) ∧ fs.sum = x}.Finite :=
    finite_decompositions_of_energy ⊤ (wt.comp (⊤ : AddSubmonoid ↥QW).subtype)
      (fun x hx => hwtpos _ fun h => hx (Subtype.ext h))
      (fun B => (hwtfin B).preimage Subtype.val_injective.injOn)
  have h2 := finite_decompositions_prod ⊤ ⊤ h1 fun m _ => finite_decompositions_finsupp (K := J) m
  refine ⟨A, fun x => Iff.rfl, finite_decompositions_of_superadditive_bound QW (fun x => ?_)
    (fun x => bound x.1.val x.2) hb0 (fun x y => hsup _ x.1.2 _ y.1.2 _ _) A
    (fun g => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩)⟩
  exact (h2 x ⟨trivial, trivial⟩).subset fun fs hfs =>
    ⟨fun y hy => ⟨⟨trivial, trivial⟩, hfs.1 y hy⟩, hfs.2⟩

/-- A coordinate of a vector in a homogeneous basis of a direct sum is read from the component of
the degree of the basis vector. -/
theorem homogeneousBasis_repr_ne_zero {ι : Type*} {V : ℕ → Type*} [∀ n, AddCommGroup (V n)]
    [∀ n, Module ℂ (V n)] (b : Module.Basis ι ℂ (⨁ n, V n)) (deg : ι → ℕ)
    (hb : ∀ i, ∃ c, b i = DirectSum.of V (deg i) c) (x : ⨁ n, V n) (i : ι)
    (h : b.repr x i ≠ 0) : x (deg i) ≠ 0 := by
  classical
  intro h0
  let p : (⨁ n, V n) →ₗ[ℂ] (⨁ n, V n) :=
    (DirectSum.lof ℂ ℕ V (deg i)).comp (DirectSum.component ℂ ℕ V (deg i))
  let f : (⨁ n, V n) →ₗ[ℂ] ℂ := (Finsupp.lapply i).comp b.repr.toLinearMap
  have h1 : f.comp p = f := by
    refine b.ext fun k => ?_
    obtain ⟨c, hc⟩ := hb k
    show b.repr (DirectSum.lof ℂ ℕ V (deg i) ((b k) (deg i))) i = b.repr (b k) i
    by_cases hk : deg k = deg i
    · have h2 : DirectSum.lof ℂ ℕ V (deg i) ((b k) (deg i)) = b k := by
        rw [hc, ← hk, DirectSum.of_eq_same]
        rfl
      rw [h2]
    · have h2 : (b k) (deg i) = 0 := by rw [hc, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hk)]
      rw [h2, map_zero, map_zero, Finsupp.zero_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne]
      rintro rfl
      exact hk rfl
  have h3 : f (p x) = f x := LinearMap.congr_fun h1 x
  have h4 : p x = 0 := by
    show DirectSum.lof ℂ ℕ V (deg i) (x (deg i)) = 0
    rw [h0, map_zero]
  rw [h4, map_zero] at h3
  exact h h3.symm

end HodgeAtoms
