module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.FieldTheory.Minpoly.Field

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- For a quasi-compact, locally quasi-finite morphism of schemes `p : I ⟶ T`, the set of lifts of
any field point `g : Spec K ⟶ T` to `I` is finite: the fibre product `I ×_T Spec K` is finite over
`Spec K`, so it has finitely many sections over `Spec K`. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.generic_stabilizer_order.exists_open_constant.lift_set_finite"]
theorem lift_set_finite {I T : Scheme.{u}} (p : I ⟶ T) [LocallyQuasiFinite p]
    [QuasiCompact p] (K : Type u) [Field K] (g : Spec (.of K) ⟶ T) :
    Finite {σ : Spec (.of K) ⟶ I // σ ≫ p = g} := by
  classical
  have : IsLocallyArtinian (Spec (.of K)) := Scheme.isLocallyArtinianScheme_Spec.mpr inferInstance
  let sndM := Limits.pullback.snd p g
  have hf : IsFinite sndM := IsFinite.of_locallyQuasiFinite _
  have hAff : IsAffine (Limits.pullback p g) := isAffine_of_isAffineHom sndM
  -- The finite ring map `K →+* Γ(I ×_T Spec K)` induced by the base change `sndM`.
  have hφfin : ((Scheme.ΓSpecIso (.of K)).inv ≫ sndM.appTop).hom.Finite := by
    have htop : sndM.appTop.hom.Finite := Scheme.Hom.finite_appTop _
    have hiso : ((Scheme.ΓSpecIso (.of K)).inv).hom.Finite :=
      RingHom.Finite.of_surjective _
        ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance).surjective
    exact (RingHom.Finite.comp htop hiso)
  let : Algebra K ↥(Γ(Limits.pullback p g, ⊤)) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ sndM.appTop).hom.toAlgebra
  have : Module.Finite K ↥(Γ(Limits.pullback p g, ⊤)) := hφfin
  have : FiniteDimensional K ↥(Γ(Limits.pullback p g, ⊤)) := inferInstance
  refine Finite.of_injective (fun σ ↦
    let m := Limits.pullback.lift (f := p) (g := g) σ.1 (𝟙 (Spec (.of K)))
      (by rw [Category.id_comp]; exact σ.2)
    ({ toRingHom := (m.appTop ≫ (Scheme.ΓSpecIso (.of K)).hom).hom
       commutes' := by
         have hsec : m ≫ sndM = 𝟙 _ := Limits.pullback.lift_snd _ _ _
         have hcat : (Scheme.ΓSpecIso (.of K)).inv ≫ sndM.appTop ≫
             (m.appTop ≫ (Scheme.ΓSpecIso (.of K)).hom) = 𝟙 _ := by
           calc (Scheme.ΓSpecIso (.of K)).inv ≫ sndM.appTop ≫
                   (m.appTop ≫ (Scheme.ΓSpecIso (.of K)).hom)
               = (Scheme.ΓSpecIso (.of K)).inv ≫ ((sndM.appTop ≫ m.appTop) ≫
                   (Scheme.ΓSpecIso (.of K)).hom) := by rw [Category.assoc]
             _ = (Scheme.ΓSpecIso (.of K)).inv ≫ ((m ≫ sndM).appTop ≫
                   (Scheme.ΓSpecIso (.of K)).hom) := by rw [Scheme.Hom.comp_appTop]
             _ = 𝟙 _ := by simp [hsec, Category.id_comp, Iso.inv_hom_id]
         have h : (((((Scheme.ΓSpecIso (.of K)).hom).hom.comp ((m.appTop).hom)).comp
                 ((sndM.appTop).hom)).comp (((Scheme.ΓSpecIso (.of K)).inv).hom)) = RingHom.id K :=
           congrArg CommRingCat.Hom.hom hcat
         have e : algebraMap K ↥(Γ(Limits.pullback p g, ⊤)) =
             ((Scheme.ΓSpecIso (.of K)).inv ≫ sndM.appTop).hom := rfl
         intro x
         rw [e]
         exact DFunLike.congr_fun h x } :
         ↥(Γ(Limits.pullback p g, ⊤)) →ₐ[K] K)) ?_
  intro σ₁ σ₂ h
  let m₁ := Limits.pullback.lift (f := p) (g := g) σ₁.1 (𝟙 (Spec (.of K)))
    (by rw [Category.id_comp]; exact σ₁.2)
  let m₂ := Limits.pullback.lift (f := p) (g := g) σ₂.1 (𝟙 (Spec (.of K)))
    (by rw [Category.id_comp]; exact σ₂.2)
  -- Equality of algebra maps gives m₁.appTop = m₂.appTop
  have hcat : m₁.appTop ≫ (Scheme.ΓSpecIso (.of K)).hom =
      m₂.appTop ≫ (Scheme.ΓSpecIso (.of K)).hom :=
    CommRingCat.hom_ext (congrArg AlgHom.toRingHom h)
  have htop : m₁.appTop = m₂.appTop := by
    have h' := congrArg (· ≫ (Scheme.ΓSpecIso (.of K)).inv) hcat
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h'
    exact h'
  -- Conjugate by the affine chart: two maps between Specs agree since their ring maps do.
  obtain ⟨θ₁, hθ₁⟩ := Spec.map_surjective (m₁ ≫ (Limits.pullback p g).isoSpec.hom)
  obtain ⟨θ₂, hθ₂⟩ := Spec.map_surjective (m₂ ≫ (Limits.pullback p g).isoSpec.hom)
  have hζ : (m₁ ≫ (Limits.pullback p g).isoSpec.hom).appTop =
      (m₂ ≫ (Limits.pullback p g).isoSpec.hom).appTop := by
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, htop]
  have hnat : (Scheme.ΓSpecIso (Γ(Limits.pullback p g, ⊤))).hom ≫ θ₁ =
      (Scheme.ΓSpecIso (Γ(Limits.pullback p g, ⊤))).hom ≫ θ₂ := by
    have hζ' := congrArg (· ≫ (Scheme.ΓSpecIso (.of K)).hom) hζ
    simp only [← hθ₁, ← hθ₂, Scheme.ΓSpecIso_naturality] at hζ'
    exact hζ'
  have hθ : θ₁ = θ₂ := by
    have h' := congrArg ((Scheme.ΓSpecIso (Γ(Limits.pullback p g, ⊤))).inv ≫ ·) hnat
    simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] at h'
    exact h'
  have hζeq : m₁ ≫ (Limits.pullback p g).isoSpec.hom =
      m₂ ≫ (Limits.pullback p g).isoSpec.hom :=
    hθ₁.symm.trans ((congrArg Spec.map hθ).trans hθ₂)
  have hmeq : m₁ = m₂ := by
    have h' := congrArg (· ≫ (Limits.pullback p g).isoSpec.inv) hζeq
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h'
    exact h'
  have e1 : m₁ ≫ Limits.pullback.fst p g = σ₁.1 :=
    Limits.pullback.lift_fst σ₁.1 (𝟙 _) _
  have e2 : m₂ ≫ Limits.pullback.fst p g = σ₂.1 :=
    Limits.pullback.lift_fst σ₂.1 (𝟙 _) _
  exact Subtype.ext (e1.symm.trans ((congrArg (· ≫ Limits.pullback.fst p g) hmeq).trans e2))

end HodgeAtoms.Stack.IntegralSubstack
