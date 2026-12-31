module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace RelativeDmCotangentPresentationMap

/-- Transport a presentation map along compatible invertible 2-cells on the horizontal
stack morphisms, keeping the underlying atlas scheme morphisms unchanged. -/
@[blueprint "relative_dm_cotangent_presentation_map_transport"]
def transport
    {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f}
    {A' : RelativeDmCotangentPresentation f'}
    {g₁ g₂ : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h₁ h₂ : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e₁ : g₁ ≫ f ≅ f' ≫ h₁}
    (P : RelativeDmCotangentPresentationMap A A' g₁ h₁ e₁)
    (α : g₁ ≅ g₂) (β : h₁ ≅ h₂)
    (e₂ : g₂ ≫ f ≅ f' ≫ h₂)
    (hcompat :
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) α f ≪≫ e₂ =
        e₁ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) f' β) :
    RelativeDmCotangentPresentationMap A A' g₂ h₂ e₂ where
  sourceMap := P.sourceMap
  baseMap := P.baseMap
  sourceComm := P.sourceComm ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) A'.source.map α
  baseComm := P.baseComm ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) A'.base.map β
  chartsComm := P.chartsComm
  coherent := by
    have aux : ∀ {𝓑 : Type (u + 2)} [Bicategory 𝓑]
        {U₀ U₁ V₀ V₁ X₀ S₀ X₁ S₁ : 𝓑}
        {f : X₀ ⟶ S₀} {f' : X₁ ⟶ S₁}
        {g₁ g₂ : X₁ ⟶ X₀} {h₁ h₂ : S₁ ⟶ S₀}
        {k : U₁ ⟶ U₀} {l : V₁ ⟶ V₀} {p : U₀ ⟶ V₀} {q : U₁ ⟶ V₁}
        {src : U₀ ⟶ X₀} {src' : U₁ ⟶ X₁} {tgt : V₀ ⟶ S₀} {tgt' : V₁ ⟶ S₁}
        {e₁ : g₁ ≫ f ≅ f' ≫ h₁} {e₂ : g₂ ≫ f ≅ f' ≫ h₂}
        (α : g₁ ≅ g₂) (β : h₁ ≅ h₂)
        (hcompat : Bicategory.whiskerRightIso α f ≪≫ e₂ = e₁ ≪≫ Bicategory.whiskerLeftIso f' β)
        (sourceComm : k ≫ src ≅ src' ≫ g₁)
        (baseComm : l ≫ tgt ≅ tgt' ≫ h₁)
        (chartComm : p ≫ tgt ≅ src ≫ f)
        (chartComm' : q ≫ tgt' ≅ src' ≫ f')
        (d : q ≫ l ≅ k ≫ p),
        ((((Bicategory.whiskerRightIso sourceComm f).trans
            (((Bicategory.associator src' g₁ f).trans
              (Bicategory.whiskerLeftIso src' e₁)).trans
              (Bicategory.associator src' f' h₁).symm)).trans
          (Bicategory.whiskerRightIso chartComm'.symm h₁)).trans
          (((Bicategory.associator q tgt' h₁).trans
            (Bicategory.whiskerLeftIso q baseComm).symm).trans
            (Bicategory.associator q l tgt).symm)).trans
          (Bicategory.whiskerRightIso d tgt) =
        ((Bicategory.associator k src f).trans
          (Bicategory.whiskerLeftIso k chartComm).symm).trans
          (Bicategory.associator k p tgt).symm →
        ((((Bicategory.whiskerRightIso (sourceComm ≪≫ Bicategory.whiskerLeftIso src' α) f).trans
            (((Bicategory.associator src' g₂ f).trans
              (Bicategory.whiskerLeftIso src' e₂)).trans
              (Bicategory.associator src' f' h₂).symm)).trans
          (Bicategory.whiskerRightIso chartComm'.symm h₂)).trans
          (((Bicategory.associator q tgt' h₂).trans
            (Bicategory.whiskerLeftIso q (baseComm ≪≫ Bicategory.whiskerLeftIso tgt' β)).symm).trans
            (Bicategory.associator q l tgt).symm)).trans
          (Bicategory.whiskerRightIso d tgt) =
        ((Bicategory.associator k src f).trans
          (Bicategory.whiskerLeftIso k chartComm).symm).trans
          (Bicategory.associator k p tgt).symm := by
      intro 𝓑 _ U₀ U₁ V₀ V₁ X₀ S₀ X₁ S₁ f f' g₁ g₂ h₁ h₂ k l p q src src' tgt tgt'
        e₁ e₂ α β hcompat sourceComm baseComm chartComm chartComm' d hP
      apply Iso.ext
      have hPhom := congrArg Iso.hom hP
      have hchom := congrArg Iso.hom hcompat
      simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
        Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_hom,
        Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc] at hPhom hchom ⊢
      rw [← hPhom]
      congr 1
      have h1 : (src' ◁ α.hom) ▷ f ≫ (α_ src' g₂ f).hom ≫ src' ◁ e₂.hom =
          (α_ src' g₁ f).hom ≫ src' ◁ (e₁.hom ≫ f' ◁ β.hom) := by
        rw [Bicategory.associator_naturality_middle_assoc, ← Bicategory.whiskerLeft_comp, hchom]
      have h2 : src' ◁ (f' ◁ β.hom) ≫ (α_ src' f' h₂).inv =
          (α_ src' f' h₁).inv ≫ (src' ≫ f') ◁ β.hom := by
        rw [Iso.comp_inv_eq, Category.assoc, Bicategory.associator_naturality_right,
          Iso.inv_hom_id_assoc]
      have h3 : (src' ≫ f') ◁ β.hom ≫ chartComm'.inv ▷ h₂ =
          chartComm'.inv ▷ h₁ ≫ (q ≫ tgt') ◁ β.hom :=
        Bicategory.whisker_exchange chartComm'.inv β.hom
      have h4 : (q ≫ tgt') ◁ β.hom ≫ (α_ q tgt' h₂).hom =
          (α_ q tgt' h₁).hom ≫ q ◁ (tgt' ◁ β.hom) :=
        Bicategory.associator_naturality_right q tgt' β.hom
      rw [reassoc_of% h1, Bicategory.whiskerLeft_comp, Category.assoc, reassoc_of% h2,
        reassoc_of% h3, reassoc_of% h4]
      simp only [← Bicategory.whiskerLeft_comp_assoc, Iso.hom_inv_id, Bicategory.whiskerLeft_id,
        Category.id_comp]
    exact aux (𝓑 := SchPseudofunctor.{u}) α β hcompat P.sourceComm P.baseComm
      A.chartComm A'.chartComm _ P.coherent

end RelativeDmCotangentPresentationMap

end HodgeAtoms.Stack
