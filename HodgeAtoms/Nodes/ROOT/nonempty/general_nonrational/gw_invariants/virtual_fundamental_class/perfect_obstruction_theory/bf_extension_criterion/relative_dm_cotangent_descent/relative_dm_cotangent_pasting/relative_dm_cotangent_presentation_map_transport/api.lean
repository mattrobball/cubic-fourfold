module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_transport
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_transport

public section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace RelativeDmCotangentPresentationMap

/-- The source-map and source-comparison pair of a transported presentation
map is the original pair with the comparison postcomposed by the whiskered
source 2-cell. -/
theorem transport_sourcePair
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
    (⟨(P.transport α β e₂ hcompat).sourceMap,
        (P.transport α β e₂ hcompat).sourceComm⟩ :
      Σ k : A'.source.U ⟶ A.source.U,
        HodgeAtoms.Stack.ofPresheafHom (yoneda.map k) ≫ A.source.map ≅
          A'.source.map ≫ g₂) =
    ⟨P.sourceMap,
      P.sourceComm ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
        A'.source.map α⟩ := by
  rfl

/-- The base-map and base-comparison pair of a transported presentation
map is the original pair with the comparison postcomposed by the whiskered
base 2-cell. -/
theorem transport_basePair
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
    (⟨(P.transport α β e₂ hcompat).baseMap,
        (P.transport α β e₂ hcompat).baseComm⟩ :
      Σ k : A'.base.U ⟶ A.base.U,
        HodgeAtoms.Stack.ofPresheafHom (yoneda.map k) ≫ A.base.map ≅
          A'.base.map ≫ h₂) =
    ⟨P.baseMap,
      P.baseComm ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
        A'.base.map β⟩ := by
  rfl

end RelativeDmCotangentPresentationMap

end HodgeAtoms.Stack
