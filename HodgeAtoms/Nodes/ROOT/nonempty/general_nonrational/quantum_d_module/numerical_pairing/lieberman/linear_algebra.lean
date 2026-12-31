module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Basic.Complex.Basic

@[expose] public section

namespace HodgeAtoms

/-- A rational vanishing criterion for a complex linear functional. Left nondegeneracy of `B`
gives a rational representing vector for `φQ`. The vanishing of `φ` on `P` puts that vector's
image in `V11`. The remaining vanishing hypotheses give it zero self-pairing and zero pairing
with `h`, so the strict negativity hypothesis forces it to be zero. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.linear_algebra"]
theorem liebermanLinearAlgebra
    {H : Type*} [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ι : H →+ V) (hι : Function.Injective ι)
    (hspan : Submodule.span ℂ (Set.range ι) = ⊤)
    (BQ : H →ₗ[ℚ] H →ₗ[ℚ] ℚ) (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ)
    (hB : ∀ x y, B (ι x) (ι y) = (BQ x y : ℂ))
    (hBnd : ∀ v, (∀ w, B v w = 0) → v = 0)
    (φQ : H →ₗ[ℚ] ℚ) (φ : V →ₗ[ℂ] ℂ) (hφ : ∀ x, φ (ι x) = (φQ x : ℂ))
    (V11 P : Submodule ℂ V) (hsup : V11 ⊔ P = ⊤)
    (horth₁ : ∀ u ∈ V11, ∀ p ∈ P, B u p = 0) (horth₂ : ∀ p ∈ P, ∀ u ∈ V11, B p u = 0)
    (hφP : ∀ p ∈ P, φ p = 0)
    (h : H) (hh : φQ h = 0)
    (hdiv : ∀ x, ι x ∈ V11 → φQ x = 0)
    (hHR : ∀ x, ι x ∈ V11 → BQ x h = 0 → x ≠ 0 → BQ x x < 0) :
    φ = 0 := by
  -- Two complex functionals agreeing on rational classes agree.
  have extQ : ∀ f g : V →ₗ[ℂ] ℂ, (∀ x, f (ι x) = g (ι x)) → f = g := fun f g hfg =>
    LinearMap.ext_on_range hspan hfg
  -- `BQ` is injective, hence onto the dual.
  have hinj : Function.Injective BQ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    apply hι
    rw [map_zero]
    apply hBnd
    have : B (ι x) = 0 := extQ _ _ fun y => by
      rw [hB, hx]; simp
    intro w
    rw [this, LinearMap.zero_apply]
  have hsurj : Function.Surjective BQ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ℚ) (V := H)).symm).mp hinj
  obtain ⟨b, hb⟩ := hsurj φQ
  have hBb : B (ι b) = φ := extQ _ _ fun y => by rw [hB, hφ, hb]
  -- The representing class has type `(1,1)`.
  have hb11 : ι b ∈ V11 := by
    have hmem : ι b ∈ V11 ⊔ P := hsup ▸ Submodule.mem_top
    obtain ⟨u, hu, p, hp, hup⟩ := Submodule.mem_sup.mp hmem
    have hp0 : p = 0 := by
      apply hBnd
      intro w
      have hw : w ∈ V11 ⊔ P := hsup ▸ Submodule.mem_top
      obtain ⟨u', hu', p', hp', rfl⟩ := Submodule.mem_sup.mp hw
      have hpeq : p = ι b - u := by rw [← hup]; abel
      rw [map_add, horth₂ p hp u' hu', zero_add, hpeq, map_sub, LinearMap.sub_apply, hBb,
        hφP p' hp', horth₁ u hu p' hp', sub_zero]
    rw [← hup, hp0, add_zero]
    exact hu
  -- Hodge–Riemann forces the representing class to vanish.
  have hbb : BQ b b = 0 := by rw [hb]; exact hdiv b hb11
  have hbh : BQ b h = 0 := by rw [hb]; exact hh
  have hb0 : b = 0 := by
    by_contra hne
    have := hHR b hb11 hbh hne
    rw [hbb] at this
    exact lt_irrefl _ this
  rw [← hBb, hb0, map_zero, map_zero]

end HodgeAtoms
