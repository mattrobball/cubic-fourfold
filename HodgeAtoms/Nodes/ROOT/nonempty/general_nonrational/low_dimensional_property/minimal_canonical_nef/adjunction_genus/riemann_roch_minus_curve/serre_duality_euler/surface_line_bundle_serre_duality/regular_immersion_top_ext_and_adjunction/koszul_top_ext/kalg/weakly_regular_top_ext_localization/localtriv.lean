module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Localization
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.CategoryTheory.Abelian.Projective.Ext
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import StacksFrontier.LinearAlgebra.ExteriorPower.ProdInvertible
import TauCeti.LinearAlgebra.BilinearMap.Multilinear
import TauCeti.LinearAlgebra.ExteriorPower.Basic

public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

universe u

/-- An invertible module `Pg` over `Bg = Ag/(f)` is trivial if some `Bg`-linear
functional `α` on `Pg` takes a unit value at a point `w`, and `Pg` is generated
over `Ag` by the images of points of `P` under `hmk`. The inverse is built from
the rank-one identity in an invertible module. Extracted from muse-1216-8ffi
uniqueness (the functional there is the localized `φ` with `φ p = mk g`). -/
theorem weaklyRegularTopExtLocalizedFamily_localTrivialization
    {A : Type u} [CommRing A] {c : ℕ} (f : Fin c → A)
    (P : Type u) [AddCommGroup P]
      [Module (A ⧸ Ideal.ofList (List.ofFn f)) P] [Module A P]
      [IsScalarTower A (A ⧸ Ideal.ofList (List.ofFn f)) P]
      [Module.Invertible (A ⧸ Ideal.ofList (List.ofFn f)) P]
    (g : A) :
    let S := Submonoid.powers g
    let Ag := Localization S
    let fg : Fin c → Ag := fun i => algebraMap A Ag (f i)
    let Ig : Ideal Ag := Ideal.ofList (List.ofFn fg)
    let Bg := Ag ⧸ Ig
    let Pg := Shrink.{u} (LocalizedModule S P)
    ∀ (hP : Module.IsTorsionBySet Ag Pg Ig),
      letI : Module Bg Pg := Module.IsTorsionBySet.module hP
      Module.Invertible Bg Pg →
      ∀ (α : Pg →ₗ[Bg] Bg) (w : Pg),
        IsUnit (α w) →
        ∀ (hmk : P → Pg),
          (∀ z : Pg, ∃ (q : P) (a : Ag), z = a • hmk q) →
          Nonempty (Pg ≃ₗ[Bg] Bg) := by
  intro S Ag fg Ig Bg Pg hP hInv α w hαw hmk hgen
  letI : Module Bg Pg := Module.IsTorsionBySet.module hP
  haveI := hInv
  have hTorsBg : Module.IsTorsionBySet Ag Bg Ig := by
    intro m a
    show (Ideal.Quotient.mk _ (a : Ag)) * m = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr a.2, zero_mul]
  have hαAg : ∀ (a : Ag) (w : Pg), α (a • w) = a • α w := by
    intro a w
    calc α (a • w) = α ((Ideal.Quotient.mk Ig a) • w) :=
          congrArg α (Module.IsTorsionBySet.mk_smul hP a w).symm
      _ = (Ideal.Quotient.mk Ig a) • α w := map_smul α _ _
      _ = a • α w := Module.IsTorsionBySet.mk_smul hTorsBg a (α w)
  rcases subsingleton_or_nontrivial Bg with hsub | hnontriv
  · haveI := hsub
    haveI : Subsingleton Pg :=
      ⟨fun a b => by
        have ha : a = 0 := by
          rw [← one_smul Bg a, Subsingleton.elim (1 : Bg) 0]
          exact zero_smul Bg a
        have hb : b = 0 := by
          rw [← one_smul Bg b, Subsingleton.elim (1 : Bg) 0]
          exact zero_smul Bg b
        rw [ha, hb]⟩
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  · haveI := hnontriv
    obtain ⟨u, hu⟩ := hαw
    have hrank1 : ∀ (ψ : Pg →ₗ[Bg] Bg) (x y : Pg),
        ψ x • y = ψ y • x := by
      have hscalar : ∀ (ψ₁ ψ₂ : Pg →ₗ[Bg] Bg) (x y : Pg),
          ψ₁ x * ψ₂ y = ψ₁ y * ψ₂ x := by
        intro ψ₁ ψ₂ x y
        have hB : LinearMap.IsAlt (LinearMap.smulRight ψ₁ ψ₂ -
            (LinearMap.smulRight ψ₁ ψ₂).flip) := by
          intro v
          simp [LinearMap.flip_apply, LinearMap.smulRight_apply]
        let Alt := hB.toAlternatingMap
        have hAlt : Alt ![x, y] = ψ₁ x * ψ₂ y - ψ₁ y * ψ₂ x := by
          rw [LinearMap.IsAlt.toAlternatingMap_apply]
          simp [LinearMap.flip_apply, LinearMap.smulRight_apply, smul_eq_mul]
        haveI : Subsingleton (⋀[Bg]^2 Pg) :=
          Stacks.exteriorPower.subsingleton_of_invertible _ 0
        have hzero : exteriorPower.ιMulti Bg 2 ![x, y] = 0 :=
          Subsingleton.elim _ _
        have hF : exteriorPower.alternatingMapLinearEquiv Alt
            (exteriorPower.ιMulti Bg 2 ![x, y]) =
            ψ₁ x * ψ₂ y - ψ₁ y * ψ₂ x := by
          rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
          exact hAlt
        rw [hzero, map_zero] at hF
        exact sub_eq_zero.mp hF.symm
      intro ψ x y
      by_contra hne
      obtain ⟨ψ₂, hψ⟩ : ∃ f : Module.Dual Bg Pg,
          f (ψ x • y - ψ y • x) ≠ 0 :=
        Module.Projective.exists_dual_ne_zero _ (sub_ne_zero.mpr hne)
      apply hψ
      simp [map_sub, hscalar ψ ψ₂ x y]
    let β : Bg →ₗ[Bg] Pg :=
      LinearMap.toSpanSingleton _ _ (((↑u⁻¹ : Bg)) • w)
    have hαβ : α (β 1) = 1 := by
      have hβ1 : β 1 = ((↑u⁻¹ : Bg)) • w :=
        LinearMap.toSpanSingleton_apply_one ..
      rw [hβ1, map_smul, ← hu]
      simp [smul_eq_mul]
    have hcore : ∀ q : P, β (α (hmk q)) = hmk q := by
      intro q
      have hβ : β (α (hmk q)) = (α (hmk q)) • β 1 := by
        simpa [smul_eq_mul] using map_smul β (α (hmk q)) (1 : Bg)
      rw [hβ, LinearMap.toSpanSingleton_apply_one, smul_comm,
        hrank1 α (hmk q) w, ← hu]
      simp [smul_smul]
    have hβα : ∀ z : Pg, β (α z) = z := by
      intro z
      obtain ⟨q, a, hz⟩ := hgen z
      have hβAg : ∀ (a : Ag) (w : Bg),
          β (a • w) = a • β w := by
        intro a w
        calc β (a • w) = β ((Ideal.Quotient.mk Ig a) • w) :=
              congrArg β (Module.IsTorsionBySet.mk_smul hTorsBg a w).symm
          _ = (Ideal.Quotient.mk Ig a) • β w := map_smul β _ _
          _ = a • β w := Module.IsTorsionBySet.mk_smul hP a (β w)
      rw [hz]
      calc β (α (a • hmk q))
          = β (a • α (hmk q)) := congrArg β (hαAg a _)
        _ = a • β (α (hmk q)) := hβAg a _
        _ = a • hmk q := by rw [hcore q]
    exact ⟨⟨α, β, hβα, fun b => by
      have hb1 : β b = b • β 1 := by
        rw [← map_smul β b (1 : Bg)]
        simp
      show α (β b) = b
      rw [hb1]
      exact (map_smul α b (β 1)).trans (by simp [hαβ, smul_eq_mul])⟩⟩

end HodgeAtoms
