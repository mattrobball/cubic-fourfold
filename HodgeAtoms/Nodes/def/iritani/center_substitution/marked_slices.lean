module

public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_value
public import Mathlib.Analysis.SpecialFunctions.Exponential
import HodgeAtoms.Nodes.«def».iritani.center_substitution.marked_push
import Mathlib.Topology.Algebra.InfiniteSum.Ring

public section

open scoped Classical
open Polynomial

namespace HodgeAtoms

variable {G G' M M' : Type*} [AddCommMonoid G] [AddCommMonoid G']
    [AddCommMonoid M] [AddCommMonoid M'] {T : TwistData G} {T' : TwistData G'}
    {U : TwistData M} {U' : TwistData M'}
    (Φ : TwistKernel T T') (Ψ : TwistKernel U U')
    (e : M ≃+ G × ℤ) (e' : M' ≃+ G' × ℤ)
    (hker : ∀ p q, Ψ.ker p q = if (e p).2 = (e' q).2 then Φ.ker (e p).1 (e' q).1 else 0)
    (hsrc : ∀ q, Ψ.src q = (Φ.src (e' q).1).image (fun p => e.symm (p, (e' q).2)))


include hker in
/-- A weight independent of the mark and the condition on the fibre over
zero are preserved by marking the kernel. -/
theorem TwistKernel.marked_weight_zero
    (hK : ∀ p, p ∈ U.K → (e p).1 ∈ T.K)
    {wt : G →+ ℤ} {wt' : G' →+ ℤ}
    (hwt : ∀ p q, p ∈ T.K → Φ.ker p q ≠ 0 → wt p = wt' q)
    (hzero : ∀ p, p ∈ T.K → Φ.ker p 0 ≠ 0 → p = 0) :
    (∀ p q, p ∈ U.K → Ψ.ker p q ≠ 0 → wt (e p).1 = wt' (e' q).1) ∧
    ∀ p, p ∈ U.K → Ψ.ker p 0 ≠ 0 → p = 0 := by
  constructor
  · intro p q hp hn
    rw [hker] at hn
    split at hn
    · exact hwt _ _ (hK p hp) hn
    · exact (hn rfl).elim
  · intro p hp hn
    rw [hker, map_zero, Prod.fst_zero, Prod.snd_zero] at hn
    split at hn
    · next hs =>
      apply e.injective
      rw [map_zero]
      exact Prod.ext (hzero _ (hK p hp) hn) hs
    · exact (hn rfl).elim

include hker hsrc

/-- A series extended by zero in the mark maps to the extension by zero
of the original image. -/
theorem TwistKernel.marked_hom_slice
    (f : TwistSeries T) (F : TwistSeries U)
    (hF : ∀ p n, F.coeff (e.symm (p, n)) = if n = 0 then f.coeff p else 0)
    (q : G') (n : ℤ) (hq : q ∈ T'.K ∧ T'.good q)
    (hy : e'.symm (q, n) ∈ U'.K ∧ U'.good (e'.symm (q, n))) :
    (Ψ.hom F).coeff (e'.symm (q, n)) = if n = 0 then (Φ.hom f).coeff q else 0 := by
  rw [Ψ.hom_coeff F hy, Φ.hom_coeff f hq]
  have hs := TwistKernel.marked_sum Φ Ψ e e' hker hsrc F.coeff q n
  simp only [smul_eq_mul, hF] at hs
  rw [hs]
  by_cases hn : n = 0 <;> simp [hn]

/-- Mark zero gives the usual image and a single insertion at the origin
survives at mark one. Taking the insertion to be zero also covers the
polynomial input. -/
theorem TwistKernel.marked_input_slice {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (v : G → V) (a : V) (w : M → V)
    (hw : ∀ p n, w (e.symm (p, n)) =
      (if n = 0 then v p else 0) + (if p = 0 ∧ n = 1 then a else 0))
    (q : G') (n : ℤ) (hq : q ∈ T'.K ∧ T'.good q) :
    ∑ x ∈ Ψ.src (e'.symm (q, n)), Ψ.ker x (e'.symm (q, n)) • w x =
      (if n = 0 then ∑ p ∈ Φ.src q, Φ.ker p q • v p else 0) +
        (if q = 0 ∧ n = 1 then a else 0) := by
  rw [TwistKernel.marked_sum Φ Ψ e e' hker hsrc w q n]
  by_cases hn : n = 1
  swap
  · by_cases h0 : n = 0 <;> simp [hw, hn, h0]
  subst n
  rw [Finset.sum_eq_single 0]
  · rw [hw, Φ.ker_zero q hq.1 hq.2]
    by_cases hq0 : q = 0 <;> simp [hq0]
  · intro p _ hp
    simp [hw, hp]
  · intro h
    have hk : Φ.ker 0 q = 0 := by
      by_contra hn
      exact h (Φ.mem_src 0 q T.K.zero_mem T.good_zero hq.1 hq.2 hn)
    rw [hk, zero_smul]

end HodgeAtoms
