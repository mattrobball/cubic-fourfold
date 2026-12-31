module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom.api

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Step of `atlasCompositeDiagonalQuasiCompact`: the equalizer locus of two
sections of a separated presheaf morphism to a representable presheaf is
represented by a closed immersion of schemes. -/
@[blueprint "atlas_composite_diagonal_eq_locus"]
theorem atlasCompositeDiagonalEqLocus {F : SchemePresheaf.{u}} {T Z : Scheme.{u}}
    (qF : F ⟶ yoneda.obj T) (hsep : IsSeparatedHom qF)
    (σ₁ σ₂ : yoneda.obj Z ⟶ F) (z : Z ⟶ T) (h₁ : σ₁ ≫ qF = yoneda.map z)
    (h₂ : σ₂ ≫ qF = yoneda.map z) :
    ∃ (E : Scheme.{u}) (e : E ⟶ Z), IsClosedImmersion e ∧
      ∀ (T' : SchemePresheaf.{u}) (ℓ : T' ⟶ yoneda.obj Z),
        (ℓ ≫ σ₁ = ℓ ≫ σ₂) ↔ ∃ ℓE : T' ⟶ yoneda.obj E, ℓE ≫ yoneda.map e = ℓ := by
  have hd := (isSeparatedHom_iff qF).mp hsep
  have hqq : σ₁ ≫ qF = σ₂ ≫ qF := by rw [h₁, h₂]
  let pair : yoneda.obj Z ⟶ pullback qF qF := pullback.lift σ₁ σ₂ hqq
  have hpb := hd.rep.isPullback pair
  refine ⟨hd.rep.pullback pair, hd.rep.snd pair, hd.property_snd pair, fun T' ℓ => ?_⟩
  constructor
  · intro h
    let m : T' ⟶ pullback (pullback.diagonal qF) pair :=
      pullback.lift (ℓ ≫ σ₁) ℓ (by
        apply pullback.hom_ext
        · simp [pair, Category.assoc]
        · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id]
          simpa [pair] using h)
    refine ⟨m ≫ hpb.isoPullback.inv, ?_⟩
    rw [Category.assoc, IsPullback.isoPullback_inv_snd hpb]
    exact pullback.lift_snd _ _ _
  · rintro ⟨ℓE, hℓE⟩
    have hf1 : yoneda.map (hd.rep.snd pair) ≫ σ₁ = hd.rep.fst pair := by
      have hw := congrArg (· ≫ pullback.fst qF qF) hpb.w
      simpa [pair, Category.assoc] using hw.symm
    have hf2 : yoneda.map (hd.rep.snd pair) ≫ σ₂ = hd.rep.fst pair := by
      have hw := congrArg (· ≫ pullback.snd qF qF) hpb.w
      simpa [pair, Category.assoc] using hw.symm
    calc ℓ ≫ σ₁ = ℓE ≫ yoneda.map (hd.rep.snd pair) ≫ σ₁ := by rw [← hℓE, Category.assoc]
      _ = ℓE ≫ hd.rep.fst pair := by rw [hf1]
      _ = ℓE ≫ yoneda.map (hd.rep.snd pair) ≫ σ₂ := by rw [hf2]
      _ = ℓ ≫ σ₂ := by rw [← Category.assoc, hℓE]

end HodgeAtoms.Stack
