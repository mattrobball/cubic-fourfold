module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».c.square_zero_thickening
import StacksFrontier.AlgebraicGeometry.Smooth.TildeTransport
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

public section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Nodes.«def».c.square_zero_thickening (IsSquareZeroThickening)

namespace HodgeAtoms.Stack

universe u

/-- Given an affine scheme `U`, a ring `B`, two rings `T` and `W`, ring isomorphisms
`e : B ≃ T` and `w : Γ(U, ⊤) ≃ W`, and a surjective ring map `φ : T → W` with square-zero
kernel, there is a square-zero thickening `j : U ⟶ Spec B` whose map on global sections is
`w⁻¹ ∘ φ ∘ e` under the canonical identifications. -/
theorem affineObstruction_extension_spec
    (U : Scheme.{u}) [IsAffine U] (B : CommRingCat.{u})
    (T W : Type u) [CommRing T] [CommRing W]
    (e : B ≃+* T) (w : Γ(U, ⊤) ≃+* W)
    (φ : T →+* W) (hφ : Function.Surjective φ)
    (hφ2 : RingHom.ker φ ^ 2 = ⊥) :
    ∃ j : U ⟶ Spec B, IsSquareZeroThickening j ∧
      ∀ x : Γ(Spec B, ⊤),
        w (j.appTop x) = φ (e ((Scheme.ΓSpecIso B).hom x)) := by
  let σ : B →+* Γ(U, ⊤) := w.symm.toRingHom.comp (φ.comp e.toRingHom)
  let σCat : B ⟶ Γ(U, ⊤) := CommRingCat.ofHom σ
  have hσ_apply : ∀ b : B, σ b = w.symm (φ (e b)) := by
    intro b
    simp [σ, RingHom.comp_apply]
  refine ⟨U.isoSpec.hom ≫ Spec.map σCat, ?_, ?_⟩
  · have hsurj_σ : Function.Surjective σ := by
      intro y
      obtain ⟨z, hz⟩ := w.symm.surjective y
      obtain ⟨t, ht⟩ := hφ z
      obtain ⟨b, hb⟩ := e.surjective t
      refine ⟨b, ?_⟩
      rw [hσ_apply b, hb, ht, hz]
    have hsurj : Function.Surjective σCat := by
      intro y
      obtain ⟨b, hb⟩ := hsurj_σ y
      exact ⟨b, hb⟩
    have : IsClosedImmersion (Spec.map σCat) :=
      IsClosedImmersion.spec_of_surjective σCat hsurj
    have hkerσ : RingHom.ker σ ^ 2 = ⊥ := by
      rw [pow_two, eq_bot_iff, Ideal.mul_le]
      intro x hx y hy
      rw [RingHom.mem_ker] at hx hy
      have hx0 : w.symm (φ (e x)) = 0 := by
        rw [hσ_apply x] at hx
        exact hx
      have hy0 : w.symm (φ (e y)) = 0 := by
        rw [hσ_apply y] at hy
        exact hy
      have hφex : φ (e x) = 0 :=
        w.symm.injective (by rw [hx0, map_zero])
      have hφey : φ (e y) = 0 :=
        w.symm.injective (by rw [hy0, map_zero])
      have hkerφ_mul : RingHom.ker φ * RingHom.ker φ = ⊥ := by
        simpa [pow_two] using hφ2
      have hmem : e x * e y ∈ (⊥ : Ideal T) := by
        rw [← hkerφ_mul]
        exact Ideal.mul_mem_mul hφex hφey
      have hprod : e x * e y = 0 := by
        simpa using hmem
      rw [Ideal.mem_bot]
      apply e.injective
      rw [map_mul, hprod, map_zero]
    have hker2 : (U.isoSpec.hom ≫ Spec.map σCat).ker ^ 2 = 0 := by
      rw [Scheme.Hom.ker_comp_of_isIso, Scheme.Hom.ker_Spec_map,
        ← Scheme.IdealSheafData.ofIdealTop_pow]
      have hI : (Ideal.map (Scheme.ΓSpecIso B).inv.hom
          (RingHom.ker σCat.hom)) ^ 2 = ⊥ := by
        rw [← Ideal.map_pow]
        have hσcat_hom : σCat.hom = σ := rfl
        rw [hσcat_hom, hkerσ, Ideal.map_bot]
      rw [hI]
      simp
    exact ⟨inferInstance, hker2⟩
  · intro x
    have happ : (U.isoSpec.hom ≫ Spec.map σCat).appTop =
        (Spec.map σCat).appTop ≫ U.isoSpec.hom.appTop :=
      Scheme.Hom.comp_appTop U.isoSpec.hom (Spec.map σCat)
    have hU : U.isoSpec.hom.appTop = (Scheme.ΓSpecIso Γ(U, ⊤)).hom :=
      Stacks.Modules.isoSpec_hom_appTop
    have hnat : (Spec.map σCat).appTop ≫ (Scheme.ΓSpecIso Γ(U, ⊤)).hom =
        (Scheme.ΓSpecIso B).hom ≫ σCat :=
      Scheme.ΓSpecIso_naturality σCat
    have hjapp : (U.isoSpec.hom ≫ Spec.map σCat).appTop =
        (Scheme.ΓSpecIso B).hom ≫ σCat := by
      rw [happ, hU, hnat]
    have hxapp : (U.isoSpec.hom ≫ Spec.map σCat).appTop x =
        σ ((Scheme.ΓSpecIso B).hom x) := by
      rw [hjapp]
      change ((Scheme.ΓSpecIso B).hom ≫ σCat).hom x = _
      rw [CommRingCat.hom_comp, RingHom.comp_apply]
      rfl
    rw [hxapp, hσ_apply ((Scheme.ΓSpecIso B).hom x)]
    exact w.apply_symm_apply _

end HodgeAtoms.Stack
