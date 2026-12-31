module
public import TauCeti.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.Ideal.Quotient.Operations

public section
namespace HodgeAtoms

/-- If a second parameter vanishes on a flat chart of the first
parameter divisor, it is divisible by the first locally at each point
of the chart. -/
theorem bigJFixed_parameter_ratio {A B : Type*} [CommRing A] [CommRing B]
    (t u : A) (φ : (A ⧸ Ideal.span {t}) →+* B) (hf : φ.Flat)
    (hu : φ (Ideal.Quotient.mk _ u) = 0) (p : Ideal B) (hp : p ≠ ⊤) :
    ∃ f r : A, φ (Ideal.Quotient.mk _ f) ∉ p ∧ f * u = r * t := by
  let q := Ideal.Quotient.mk (Ideal.span {t})
  obtain ⟨n,a,y,ha,hy⟩ := hf.exists_eq_sum_mul_of_sum_mul_eq_zero
    (f := fun _ : Unit => q u) (x := fun _ => 1) (by simp [q,hu])
  obtain ⟨i,hi⟩ : ∃ i, φ (a () i) ∉ p := by
    by_contra! h
    apply hp
    rw [Ideal.eq_top_iff_one,ha ()]
    exact Submodule.sum_mem _ fun j _ => p.mul_mem_right _ (h j)
  obtain ⟨f,hf⟩ := Ideal.Quotient.mk_surjective (a () i)
  have h : q (f * u) = 0 := by
    rw [map_mul,show q f = _ from hf,mul_comm]
    simpa using hy i
  obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  exact ⟨f,r,hf.symm ▸ hi,hr.trans (mul_comm _ _)⟩

end HodgeAtoms
