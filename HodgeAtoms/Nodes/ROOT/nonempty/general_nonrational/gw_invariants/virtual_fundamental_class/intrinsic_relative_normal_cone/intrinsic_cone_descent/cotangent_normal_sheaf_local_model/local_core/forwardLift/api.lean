module

public import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.strongTransIsoOfCoGrothendieckMapIsoPublic
import all HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.strongTransIsoOfCoGrothendieckMapIsoPublic

public section

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal

universe u v w t s

set_option backward.isDefEq.respectTransparency false in
/-- Lift a vertical comparison through a fully faithful presentation of the
total category. Its component is the fibre arrow transported over the identity. -/
theorem chartForwardIso_preimage
    {C : Type u} [Category.{v} C] {D : Type t} [Category.{s} D]
    {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, u}}
    (m : G.CoGrothendieck ⥤ D) [m.Full] [m.Faithful]
    {d₁ d₂ : F ⟶ G}
    (e : Pseudofunctor.CoGrothendieck.map d₁ ⋙ m ≅ Pseudofunctor.CoGrothendieck.map d₂ ⋙ m)
    (he : ∀ x, (m.preimage (e.hom.app x)).base = 𝟙 x.base) :
    ∃ τ : d₁ ≅ d₂, ∀ (T : LocallyDiscrete Cᵒᵖ) (x : F.obj T),
      (τ.hom.as.app T).toNatTrans.app x =
        (m.preimage (e.hom.app ⟨T.as.unop, x⟩)).fiber ≫
          eqToHom (by
            have hb : (m.preimage (e.hom.app ⟨T.as.unop, x⟩)).base = 𝟙 T.as.unop := he _
            rw [hb]
            rfl) ≫
          (G.mapId T).hom.toNatTrans.app ((d₂.app T).toFunctor.obj x) := by
  let ε : Pseudofunctor.CoGrothendieck.map d₁ ≅ Pseudofunctor.CoGrothendieck.map d₂ :=
    NatIso.ofComponents (fun x => m.preimageIso (e.app x)) (by
      intro x y f
      apply m.map_injective
      rw [m.map_comp, m.map_comp, Functor.preimageIso_hom, Functor.preimageIso_hom,
        m.map_preimage, m.map_preimage]
      exact e.hom.naturality f)
  exact ⟨strongTransIsoOfCoGrothendieckMapIsoPublic ε he, fun _ _ => rfl⟩

end HodgeAtoms.Stack.CotangentLocal
