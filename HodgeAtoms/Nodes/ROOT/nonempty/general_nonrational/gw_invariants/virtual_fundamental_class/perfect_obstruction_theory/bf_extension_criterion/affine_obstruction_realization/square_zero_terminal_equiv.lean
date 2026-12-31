module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Defs

public noncomputable section

namespace HodgeAtoms.Stack

universe u v

/-- The scalar multiplication of a square-zero kernel: `r : R'` acts on `x : ker f` through a
chosen lift `a` of `r` (`f a = r`); the product `a * x` lies in `ker f` since `f x = 0`, and is
independent of the lift since `ker f` is square-zero. Step of the general form of
`split_square_zero_etale_ideal`. -/
def squareZeroKerSMul {A₀ R' : Type u} [CommRing A₀] [CommRing R']
    (f : A₀ →+* R') (hf : Function.Surjective f) (r : R') (x : ↥(RingHom.ker f)) :
    ↥(RingHom.ker f) :=
  ⟨Classical.choose (hf r) * x.1, by
    rw [RingHom.mem_ker, map_mul, Classical.choose_spec (hf r)]
    have h : f x.1 = 0 := x.2
    rw [h, mul_zero]⟩

/-- The kernel of a surjective ring map `f : A₀ →+* R'` with square-zero kernel is an
`R'`-module. Step of the general form of
`split_square_zero_etale_ideal`. -/
@[instance_reducible]
def squareZeroKerModule {A₀ R' : Type u} [CommRing A₀] [CommRing R']
    (f : A₀ →+* R') (hf : Function.Surjective f) (hf2 : RingHom.ker f ^ 2 = ⊥) :
    Module R' ↥(RingHom.ker f) where
  smul := squareZeroKerSMul f hf
  mul_smul r₁ r₂ x := Subtype.ext (by
    have hI2 : RingHom.ker f * RingHom.ker f = ⊥ := by rw [← pow_two]; exact hf2
    have hd : Classical.choose (hf (r₁ * r₂)) - Classical.choose (hf r₁) * Classical.choose (hf r₂)
        ∈ RingHom.ker f := by
      rw [RingHom.mem_ker, map_sub, map_mul, Classical.choose_spec (hf (r₁ * r₂)),
        Classical.choose_spec (hf r₁), Classical.choose_spec (hf r₂)]
      ring
    have hx : (Classical.choose (hf (r₁ * r₂)) - Classical.choose (hf r₁) * Classical.choose (hf r₂))
          * x.1 ∈ RingHom.ker f * RingHom.ker f :=
      Ideal.mul_mem_mul hd x.2
    rw [hI2, Ideal.mem_bot] at hx
    show Classical.choose (hf (r₁ * r₂)) * x.1
      = Classical.choose (hf r₁) * (Classical.choose (hf r₂) * x.1)
    rw [← mul_assoc]
    calc Classical.choose (hf (r₁ * r₂)) * x.1
        = (Classical.choose (hf (r₁ * r₂)) - Classical.choose (hf r₁) * Classical.choose (hf r₂)) * x.1
          + Classical.choose (hf r₁) * Classical.choose (hf r₂) * x.1 := by
          rw [sub_mul]; ring
      _ = Classical.choose (hf r₁) * Classical.choose (hf r₂) * x.1 := by rw [hx, zero_add])
  one_smul x := Subtype.ext (by
    have hI2 : RingHom.ker f * RingHom.ker f = ⊥ := by rw [← pow_two]; exact hf2
    have hx : Classical.choose (hf 1) - 1 ∈ RingHom.ker f := by
      rw [RingHom.mem_ker, map_sub, Classical.choose_spec (hf 1), map_one, sub_self]
    have h : (Classical.choose (hf 1) - 1) * x.1 ∈ RingHom.ker f * RingHom.ker f :=
      Ideal.mul_mem_mul hx x.2
    rw [hI2, Ideal.mem_bot] at h
    show Classical.choose (hf 1) * x.1 = x.1
    calc Classical.choose (hf 1) * x.1 = (Classical.choose (hf 1) - 1) * x.1 + x.1 := by
          rw [sub_mul, one_mul]; ring
      _ = x.1 := by rw [h, zero_add])
  smul_zero r := Subtype.ext (mul_zero _)
  zero_smul x := Subtype.ext (by
    have hI2 : RingHom.ker f * RingHom.ker f = ⊥ := by rw [← pow_two]; exact hf2
    have hx : Classical.choose (hf 0) ∈ RingHom.ker f := by
      rw [RingHom.mem_ker, Classical.choose_spec (hf 0)]
    have h : Classical.choose (hf 0) * x.1 ∈ RingHom.ker f * RingHom.ker f :=
      Ideal.mul_mem_mul hx x.2
    rw [hI2, Ideal.mem_bot] at h
    exact h)
  add_smul r₁ r₂ x := Subtype.ext (by
    have hI2 : RingHom.ker f * RingHom.ker f = ⊥ := by rw [← pow_two]; exact hf2
    have hd : Classical.choose (hf (r₁ + r₂)) - Classical.choose (hf r₁) - Classical.choose (hf r₂)
        ∈ RingHom.ker f := by
      rw [RingHom.mem_ker, map_sub, map_sub, Classical.choose_spec (hf (r₁ + r₂)),
        Classical.choose_spec (hf r₁), Classical.choose_spec (hf r₂)]
      ring
    have h : (Classical.choose (hf (r₁ + r₂)) - Classical.choose (hf r₁) - Classical.choose (hf r₂))
          * x.1 ∈ RingHom.ker f * RingHom.ker f :=
      Ideal.mul_mem_mul hd x.2
    rw [hI2, Ideal.mem_bot] at h
    show Classical.choose (hf (r₁ + r₂)) * x.1
      = Classical.choose (hf r₁) * x.1 + Classical.choose (hf r₂) * x.1
    calc Classical.choose (hf (r₁ + r₂)) * x.1
        = (Classical.choose (hf (r₁ + r₂)) - Classical.choose (hf r₁) - Classical.choose (hf r₂)) * x.1
          + Classical.choose (hf r₁) * x.1 + Classical.choose (hf r₂) * x.1 := by
          rw [sub_mul, sub_mul]; ring
      _ = Classical.choose (hf r₁) * x.1 + Classical.choose (hf r₂) * x.1 := by rw [h, zero_add])
  smul_add r x y := Subtype.ext
    (by show Classical.choose (hf r) * (x.1 + y.1) = Classical.choose (hf r) * x.1
          + Classical.choose (hf r) * y.1; ring)

/-- The module of a general square-zero kernel: if `φ` cuts out the first coordinate of an
extension `A₀ ↠ R'` with square-zero kernel, and `m` maps a module `M` injectively onto the
kernel of `φ`, semilinearly in `φ`, then `M` is the kernel of `f`, with scalars transported
along `w`. This is the general form of `HodgeAtoms.Stack.splitEtale_terminal_equiv`, without
the hypothesis that the thickening is split. Step of the general form of
`split_square_zero_etale_ideal`. -/
theorem squareZero_terminal_equiv
    {A₀ R' : Type u} {A S' M : Type v} [CommRing A₀] [CommRing R'] [CommRing A] [CommRing S']
    [AddCommGroup M] [Module S' M]
    (f : A₀ →+* R') (hf : Function.Surjective f) (hf2 : RingHom.ker f ^ 2 = ⊥)
    (γ : A₀ ≃+* A) (φ : A →+* S') (w : R' ≃+* S')
    (hφ : ∀ x, φ (γ x) = w (f x)) (m : M →+ A) (hm : Function.Injective m)
    (hrange : ∀ a, φ a = 0 ↔ a ∈ Set.range m) (hsmul : ∀ a n, m (φ a • n) = a * m n) :
    letI := squareZeroKerModule f hf hf2
    ∃ z : ↥(RingHom.ker f) ≃+ M, (∀ j, m (z j) = γ j.1) ∧
      ∀ (r : R') (j : ↥(RingHom.ker f)), z (r • j) = w r • z j := by
  letI := squareZeroKerModule f hf hf2
  have h0 : ∀ j : ↥(RingHom.ker f), ∃ n, m n = γ j.1 := fun j =>
    (hrange _).1 (by rw [hφ, j.2, map_zero])
  choose z hz using h0
  have hadd : ∀ j j', z (j + j') = z j + z j' := fun j j' =>
    hm (by
      have hsub : (j + j').1 = j.1 + j'.1 := rfl
      rw [map_add m, hz, hz, hz, hsub, γ.map_add j.1 j'.1])
  have hinj : Function.Injective z := fun j j' h => by
    have h' : γ j.1 = γ j'.1 := by rw [← hz, ← hz, h]
    exact Subtype.ext (γ.injective h')
  have hsurj : Function.Surjective z := fun y => by
    have hy : φ (m y) = 0 := (hrange _).2 ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := γ.surjective (m y)
    have hfst : f x = 0 := by
      apply w.injective
      rw [← hφ, hx, hy, map_zero]
    refine ⟨⟨x, hfst⟩, hm ?_⟩
    rw [hz]; exact hx
  refine ⟨{ Equiv.ofBijective z ⟨hinj, hsurj⟩ with map_add' := hadd }, hz, fun r j => hm ?_⟩
  have hw : w r = φ (γ (Classical.choose (hf r))) := by
    rw [hφ, Classical.choose_spec (hf r)]
  show m (z (r • j)) = m (w r • z j)
  rw [hz, hw, hsmul, hz]
  show γ (Classical.choose (hf r) * j.1) = _
  rw [map_mul γ]

end HodgeAtoms.Stack
