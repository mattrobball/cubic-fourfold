module

public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.atlas_common_refinement
import HodgeAtoms.Nodes.def.stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.def.stack_layer.users.prestable_curves.space_representation_iso_over_base

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Any two étale surjective scheme atlases `p₁ : h_{U₁} ⟶ G` and `p₂ : h_{U₂} ⟶ G` of a stack in
groupoids `G` admit a common étale surjective scheme cover `V` with étale surjective morphisms
`f₁ : V ⟶ U₁` and `f₂ : V ⟶ U₂`. -/
theorem etaleAtlas_common_cover {G : StackInGroupoids.{u}} {U₁ U₂ : Scheme.{u}}
    (p₁ : StackInGroupoids.Hom (schemeStack U₁) G)
    (p₂ : StackInGroupoids.Hom (schemeStack U₂) G)
    (hp₁E : IsRepresentableWith (HoldsViaSome @Etale) p₁)
    (hp₁S : IsRepresentableWith (HoldsViaSome @Surjective) p₁)
    (hp₂E : IsRepresentableWith (HoldsViaSome @Etale) p₂)
    (hp₂S : IsRepresentableWith (HoldsViaSome @Surjective) p₂) :
    ∃ (V : Scheme.{u}) (f₁ : V ⟶ U₁) (f₂ : V ⟶ U₂),
      Etale f₁ ∧ Surjective f₁ ∧ Etale f₂ ∧ Surjective f₂ := by
  have exists_etale_surj_rep : ∀ {U S : Scheme.{u}}
      (p : StackInGroupoids.Hom (schemeStack U) G)
      (_ : IsRepresentableWith (HoldsViaSome @Etale) p)
      (_ : IsRepresentableWith (HoldsViaSome @Surjective) p)
      (t : StackInGroupoids.Hom (schemeStack S) G),
      ∃ (R : SpaceRep p t) (π : EtalePresentation R.space),
        Etale (yoneda.preimage (π.a ≫ R.toBase)) ∧
          Surjective (yoneda.preimage (π.a ≫ R.toBase)) := by
    intro U S p hpE hpS t
    obtain ⟨R₁, π₁, hπ₁⟩ := hpE.2.2 S t
    obtain ⟨R₂, π₂, hπ₂⟩ := hpS.2.2 S t
    have hRS : HoldsViaSome @Surjective R₁.toBase :=
      (representation_invariance (P := HoldsViaSome @Surjective) (Or.inr (Or.inl rfl)) R₂ R₁).mp ⟨π₂, hπ₂⟩
    exact ⟨R₁, π₁, hπ₁,
      (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inl rfl))
        R₁.isAlgebraicSpace R₁.toBase).mp hRS π₁⟩
  obtain ⟨R₁, π₁, h₁E, h₁S⟩ := exists_etale_surj_rep p₁ hp₁E hp₁S p₂
  obtain ⟨R₂, π₂, h₂E, h₂S⟩ := exists_etale_surj_rep p₂ hp₂E hp₂S p₁
  obtain ⟨R₂', hspace, _⟩ :=
    atlas_pair_common_smooth_refinement_chart_projection_swapped_representation p₂ p₁ R₂
  obtain ⟨e', _⟩ := space_representation_iso_over_base R₂' R₁
  let e : R₂.space ≅ R₁.space := eqToIso hspace.symm ≪≫ e'
  let τ : yoneda.obj π₂.U ⟶ R₁.space := π₂.a ≫ e.hom
  have hτ : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas τ := π₂.isEtaleAtlas.comp_iso e
  let hr := π₁.isEtaleAtlas.relativelyRepresentable
  let V : Scheme.{u} := hr.pullback τ
  let q₁ : V ⟶ π₁.U := hr.fst' τ
  let q₂ : V ⟶ π₂.U := hr.snd τ
  have : Etale q₂ := π₁.isEtaleAtlas.etale_snd τ
  have : Surjective q₂ := π₁.isEtaleAtlas.surjective_snd τ
  have hpb_flip : IsPullback (yoneda.map q₂) (yoneda.map q₁) τ π₁.a :=
    (hr.isPullback' τ).flip
  have : Etale q₁ := hτ.etale.2 π₁.a (yoneda.map q₂) q₁ hpb_flip
  have : Surjective q₁ := hτ.surjective.2 π₁.a (yoneda.map q₂) q₁ hpb_flip
  have : Etale (yoneda.preimage (π₁.a ≫ R₁.toBase)) := h₁E
  have : Surjective (yoneda.preimage (π₁.a ≫ R₁.toBase)) := h₁S
  have : Etale (yoneda.preimage (π₂.a ≫ R₂.toBase)) := h₂E
  have : Surjective (yoneda.preimage (π₂.a ≫ R₂.toBase)) := h₂S
  exact ⟨V, q₂ ≫ yoneda.preimage (π₂.a ≫ R₂.toBase),
    q₁ ≫ yoneda.preimage (π₁.a ≫ R₁.toBase),
    inferInstance, inferInstance, inferInstance, inferInstance⟩

end HodgeAtoms.Stack
