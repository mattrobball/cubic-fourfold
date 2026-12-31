module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.graded

public noncomputable section

open TauCeti
open scoped Classical

namespace HodgeAtoms

local notation "LoopSeries[" parity "," energy "]" =>
  NovikovSeries (SuperMvPowerSeries parity (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
    (LaurentSeries (LaurentPolynomial ℂ)))) _ energy

/-- Matrix multiplication preserves weighted homogeneity for weights of the form
`gr d + du * k + sum m_j wK_j + wz * z` when the source weight of the left factor equals the
target weight of the right factor. -/
theorem loopSeries_homogeneous_matrix_mul
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (gr : D →+ ℤ) (du wz : ℤ) (wK : K → ℤ)
    {sX tX sY tY : K → ℤ} (hst : sX = tY)
    (X Y : Matrix K K (LoopSeries[p, e]))
    (hX : ∀ i j d m k z,
      ((((X i j).coeff d).coeff m).coeff k).coeff z ≠ 0 →
      gr d + du * k + m.sum (fun a b => (b : ℤ) * wK a) + wz * z = sX j - tX i)
    (hY : ∀ i j d m k z,
      ((((Y i j).coeff d).coeff m).coeff k).coeff z ≠ 0 →
      gr d + du * k + m.sum (fun a b => (b : ℤ) * wK a) + wz * z = sY j - tY i) :
    ∀ i j d m k z,
      (((((X * Y) i j).coeff d).coeff m).coeff k).coeff z ≠ 0 →
      gr d + du * k + m.sum (fun a b => (b : ℤ) * wK a) + wz * z = sY j - tX i := by
  classical
  subst hst
  let A0 := LaurentSeries (LaurentPolynomial ℂ)
  let G : ℤ → AddSubgroup A0 := fun m =>
    { carrier := {x | ∀ k z, (x.coeff k).coeff z ≠ 0 → du * k + wz * z = m}
      zero_mem' := fun k z hk => absurd rfl hk
      add_mem' := fun {x y} hx hy k z hk => by
        by_cases h : (x.coeff k).coeff z = 0
        · apply hy
          intro hy0
          apply hk
          rw [HahnSeries.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h, hy0,
            add_zero]
        · exact hx k z h
      neg_mem' := fun {x} hx k z hk => by
        apply hx
        intro h0
        apply hk
        rw [HahnSeries.coeff_neg, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, h0, neg_zero] }
  have hcoeff_sum (s : Finset (ℤ × ℤ)) (g : ℤ × ℤ → LaurentPolynomial ℂ) (z : ℤ) :
      (∑ q ∈ s, g q).coeff z = ∑ q ∈ s, (g q).coeff z := by
    induction s using Finset.induction with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, ih]
  have hGmul : ∀ i j a b, a ∈ G i → b ∈ G j → a * b ∈ G (i + j) := by
    intro i j a b ha hb k z hk
    rw [HahnSeries.coeff_mul] at hk
    rw [hcoeff_sum] at hk
    obtain ⟨q, hq, hqne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    have hqsum : q.1 + q.2 = k := (Finset.mem_antidiagonal.mp hq).2.2
    have hsupp := AddMonoidAlgebra.support_coeff_mul_subset (a.coeff q.1) (b.coeff q.2)
      (Finsupp.mem_support_iff.2 hqne)
    obtain ⟨z1, hz1, z2, hz2, hz12⟩ := Finset.mem_add.1 hsupp
    have ha1 := ha q.1 z1 (Finsupp.mem_support_iff.1 hz1)
    have hb2 := hb q.2 z2 (Finsupp.mem_support_iff.1 hz2)
    calc
      du * k + wz * z = du * (q.1 + q.2) + wz * (z1 + z2) := by rw [hqsum, hz12]
      _ = (du * q.1 + wz * z1) + (du * q.2 + wz * z2) := by ring
      _ = i + j := by rw [ha1, hb2]
  let bulk : (K →₀ ℕ) →+ ℤ :=
    { toFun := fun m => m.sum fun j a => (a : ℤ) * wK j
      map_zero' := Finsupp.sum_zero_index
      map_add' := fun a b => Finsupp.sum_add_index'
        (fun _ => by rw [Nat.cast_zero, zero_mul])
        fun _ _ _ => by rw [Nat.cast_add, add_mul] }
  let deg : D × (K →₀ ℕ) →+ ℤ := gr.coprod bulk
  have hdeg : ∀ (d : D) (m : K →₀ ℕ),
      deg (d, m) = gr d + m.sum (fun j a => (a : ℤ) * wK j) := fun _ _ => rfl
  have hmul : ∀ (x y : LoopSeries[p, e]) (δ δ' : ℤ),
      (∀ d m k z, ((((x.coeff d).coeff m).coeff k).coeff z ≠ 0) →
        gr d + du * k + m.sum (fun j a => (a : ℤ) * wK j) + wz * z = δ) →
      (∀ d m k z, ((((y.coeff d).coeff m).coeff k).coeff z ≠ 0) →
        gr d + du * k + m.sum (fun j a => (a : ℤ) * wK j) + wz * z = δ') →
      ∀ d m k z, (((((x * y).coeff d).coeff m).coeff k).coeff z ≠ 0) →
        gr d + du * k + m.sum (fun j a => (a : ℤ) * wK j) + wz * z = δ + δ' := by
    intro x y δ δ' hx hy d m k z hk
    have hxmem : ∀ (d' : D) (m' : K →₀ ℕ),
        (x.coeff d').coeff m' ∈ G (δ - deg (d', m')) := by
      intro d' m' k' z' hk'
      have hw := hx d' m' k' z' (by intro h0; exact hk' h0)
      have hd := hdeg d' m'
      linarith
    have hymem : ∀ (d' : D) (m' : K →₀ ℕ),
        (y.coeff d').coeff m' ∈ G (δ' - deg (d', m')) := by
      intro d' m' k' z' hk'
      have hw := hy d' m' k' z' (by intro h0; exact hk' h0)
      have hd := hdeg d' m'
      linarith
    have hmem := novikovSuper_homogeneous_mul (G := G) hGmul deg hxmem hymem d m
    have hv := hmem k z hk
    have hd := hdeg d m
    linarith
  intro i j
  rw [Matrix.mul_apply]
  refine Finset.sum_induction _
    (fun w : LoopSeries[p, e] =>
      ∀ d m k z, ((((w.coeff d).coeff m).coeff k).coeff z ≠ 0) →
        gr d + du * k + m.sum (fun a b => (b : ℤ) * wK a) + wz * z = sY j - tX i)
    ?_ ?_ ?_
  · intro a b ha hb d m k z hk
    by_cases ha0 : ((((a.coeff d).coeff m).coeff k).coeff z) = 0
    · apply hb
      intro hb0
      apply hk
      rw [NovikovSeries.coeff_add, SuperMvPowerSeries.coeff_add, HahnSeries.coeff_add,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha0, hb0, add_zero]
    · exact ha d m k z ha0
  · intro d m k z hk
    exfalso
    apply hk
    rw [NovikovSeries.coeff_zero, SuperMvPowerSeries.coeff_zero, HahnSeries.coeff_zero,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  · intro l _ d m k z hk
    have h := hmul (X i l) (Y l j) (sX l - tX i) (sY j - sX l)
      (fun d' m' k' z' hk' => hX i l d' m' k' z' hk')
      (fun d' m' k' z' hk' => hY l j d' m' k' z' hk') d m k z hk
    linarith

end HodgeAtoms
