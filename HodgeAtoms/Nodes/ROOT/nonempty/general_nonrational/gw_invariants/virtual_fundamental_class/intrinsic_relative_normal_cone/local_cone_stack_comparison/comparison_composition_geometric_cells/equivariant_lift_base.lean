module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.vertical_total
public import Mathlib.CategoryTheory.Bicategory.Grothendieck

public section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe v w

/-- A natural isomorphism between total functors induced by strong transformations lies over
identities of the base category: its components have identity base arrows. -/
theorem base_eq_of_mapIso {P Q : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{v, w}}
    {α β : P ⟶ Q}
    (η : Pseudofunctor.CoGrothendieck.map α ≅ Pseudofunctor.CoGrothendieck.map β)
    (x : P.CoGrothendieck) :
    (η.hom.app x).base = 𝟙 x.base := by
  let a : Pseudofunctor.CoGrothendieck.forget P ≅
      Pseudofunctor.CoGrothendieck.forget P :=
    Functor.isoWhiskerRight η (Pseudofunctor.CoGrothendieck.forget Q)
  exact HodgeAtoms.forget_auto_trivial P a x

/-- Lift a natural isomorphism through a fully faithful functor, with the component formula. -/
theorem exists_natIso_lift {C D E : Type*}
    [Category C] [Category D] [Category E]
    (L : D ⥤ E) [L.Full] [L.Faithful]
    {F G : C ⥤ D} (θ : F ⋙ L ≅ G ⋙ L) :
    ∃ η : F ≅ G, ∀ x, L.map (η.hom.app x) = θ.hom.app x := by
  let app : ∀ x, F.obj x ≅ G.obj x := fun x =>
    { hom := L.preimage (θ.hom.app x)
      inv := L.preimage (θ.inv.app x)
      hom_inv_id := by
        apply L.map_injective
        rw [L.map_comp, L.map_preimage, L.map_preimage, L.map_id]
        exact congrArg (fun t => t.app x) θ.hom_inv_id
      inv_hom_id := by
        apply L.map_injective
        rw [L.map_comp, L.map_preimage, L.map_preimage, L.map_id]
        exact congrArg (fun t => t.app x) θ.inv_hom_id }
  have hnat : ∀ {x y : C} (k : x ⟶ y),
      F.map k ≫ (app y).hom = (app x).hom ≫ G.map k := by
    intro x y k
    apply L.map_injective
    rw [L.map_comp, L.map_comp, L.map_preimage, L.map_preimage]
    exact θ.hom.naturality k
  refine ⟨NatIso.ofComponents app (fun {x y} k => hnat k), fun x => ?_⟩
  exact L.map_preimage (θ.hom.app x)

/-- Component formula for a composite of a symmetric isomorphism, a whiskered isomorphism,
and an isomorphism. -/
theorem iso_symm_isoWhiskerLeft_iso_hom_app {C D E : Type*}
    [Category C] [Category D] [Category E]
    {S : C ⥤ D} {P Q : D ⥤ E} {L K : C ⥤ E}
    (α : S ⋙ P ≅ L) (δ : P ≅ Q) (γ : S ⋙ Q ≅ K) (x : C) :
    ((α.symm ≪≫ Functor.isoWhiskerLeft S δ ≪≫ γ).hom.app x) =
      α.inv.app x ≫ δ.hom.app (S.obj x) ≫ γ.hom.app x := by
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom]
  rfl

/-- Base component of a threefold composite in a contravariant Grothendieck category. -/
theorem coGrothendieck_hom_base_comp3 {T : Type*} [Category T]
    {G : LocallyDiscrete Tᵒᵖ ⥤ᵖ Cat} {X Y Z W : G.CoGrothendieck}
    (a : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ W) :
    (a ≫ b ≫ c).base = a.base ≫ b.base ≫ c.base := by
  simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base]

end HodgeAtoms.Stack
