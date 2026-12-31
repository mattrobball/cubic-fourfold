module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.Basic

public section

open CategoryTheory Limits

namespace HodgeAtoms

universe u v

@[blueprint "short_exact_idempotent_images"]
theorem shortExact_idempotentImages {C : Type u} [Category.{v} C] [Abelian C]
    (S : ShortComplex C) (hS : S.ShortExact)
    (a : S.X₁ ⟶ S.X₁) (b : S.X₂ ⟶ S.X₂) (c : S.X₃ ⟶ S.X₃)
    (ha : a ≫ a = a) (hb : b ≫ b = b) (_hc : c ≫ c = c)
    (hf : S.f ≫ b = a ≫ S.f) (hg : S.g ≫ c = b ≫ S.g) :
    ∃ (f : Limits.image a ⟶ Limits.image b) (g : Limits.image b ⟶ Limits.image c)
      (hfg : f ≫ g = 0),
      f ≫ Limits.image.ι b = Limits.image.ι a ≫ S.f ∧
      g ≫ Limits.image.ι c = Limits.image.ι b ≫ S.g ∧
      (ShortComplex.mk f g hfg).ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  have fixed {X : C} (e : X ⟶ X) (he : e ≫ e = e) : image.ι e ≫ e = image.ι e := by
    rw [← cancel_epi (factorThruImage e), ← Category.assoc, image.fac, he]
  let f := image.ι a ≫ S.f ≫ factorThruImage b
  let g := image.ι b ≫ S.g ≫ factorThruImage c
  have fi : f ≫ image.ι b = image.ι a ≫ S.f := by
    dsimp only [f]
    rw [Category.assoc, Category.assoc, image.fac, hf, ← Category.assoc, fixed a ha]
  have gi : g ≫ image.ι c = image.ι b ≫ S.g := by
    dsimp only [g]
    rw [Category.assoc, Category.assoc, image.fac, hg, ← Category.assoc, fixed b hb]
  have rf : factorThruImage a ≫ f = S.f ≫ factorThruImage b := by
    rw [← cancel_mono (image.ι b), Category.assoc, fi, ← Category.assoc, image.fac,
      Category.assoc, image.fac, hf]
  have rg : factorThruImage b ≫ g = S.g ≫ factorThruImage c := by
    rw [← cancel_mono (image.ι c), Category.assoc, gi, ← Category.assoc, image.fac,
      Category.assoc, image.fac, hg]
  have fg : f ≫ g = 0 := by
    rw [← cancel_mono (image.ι c), Category.assoc, gi, ← Category.assoc, fi,
      Category.assoc, S.zero, comp_zero, zero_comp]
  refine ⟨f, g, fg, fi, gi, ShortComplex.ShortExact.mk' ?_ ?_ ?_⟩
  · apply (ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero _).mpr
    have hz : (kernel.ι g ≫ image.ι b) ≫ S.g = 0 := by
      rw [Category.assoc, ← gi, ← Category.assoc, kernel.condition, zero_comp]
    let k := hS.exact.lift _ hz
    have hk : (k ≫ factorThruImage a) ≫ f = kernel.ι g := by
      rw [Category.assoc, rf, ← Category.assoc, show k ≫ S.f = _ from hS.exact.lift_f _ hz,
        ← cancel_mono (image.ι b), Category.assoc, image.fac, Category.assoc, fixed b hb]
    show kernel.ι g ≫ cokernel.π f = 0
    rw [← hk, Category.assoc, cokernel.condition, comp_zero]
  · have : Mono (f ≫ image.ι b) := fi.symm ▸ inferInstanceAs (Mono (image.ι a ≫ S.f))
    exact mono_of_mono f (image.ι b)
  · have : Epi (factorThruImage b ≫ g) :=
      rg.symm ▸ inferInstanceAs (Epi (S.g ≫ factorThruImage c))
    exact epi_of_epi (factorThruImage b) g

end HodgeAtoms
