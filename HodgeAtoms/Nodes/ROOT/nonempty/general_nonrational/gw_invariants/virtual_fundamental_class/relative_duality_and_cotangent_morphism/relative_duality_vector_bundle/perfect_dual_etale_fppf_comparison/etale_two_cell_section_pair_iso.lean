module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_functor

@[expose] public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open Bicategory
open scoped Bicategory

/-- The section-pair natural isomorphism induced by an invertible 2-cell. -/
@[blueprint "etale_two_cell_section_pair_iso"]
theorem etaleTwoCellSectionPairIso :
    ∀ {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
      {f g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (α : f ≅ g),
      ∃ (β : sectionPairFunctor f hX hY ≅ sectionPairFunctor g hX hY),
        (∀ V W (s : (sectionPairPresheaf f V hX hY).obj (op W)),
          ((β.hom.app V).hom.app (op W)) s =
            ⟨s.1, s.2 ≪≫ Bicategory.whiskerLeftIso W.v α⟩) := by
  intro X Y hX hY f g α
  let mkHom : ∀ {f₁ f₂ : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
      (γ : f₁ ≅ f₂) (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor),
      (sectionPairFunctor f₁ hX hY).obj V ⟶ (sectionPairFunctor f₂ hX hY).obj V :=
    fun {f₁ f₂} γ V =>
      ObjectProperty.homMk
        { app W := TypeCat.ofHom fun s => ⟨s.1, s.2 ≪≫ Bicategory.whiskerLeftIso W.unop.v γ⟩
          naturality W₁ W₂ k := by
            ext ⟨ψ, η⟩
            refine Sigma.ext rfl (heq_of_eq ?_)
            apply Iso.ext
            apply Pseudofunctor.StrongTrans.homCategory.ext
            intro T
            apply Cat.Hom₂.ext
            ext x
            change ((η.hom.as.app T).toNatTrans.app
                  (ULift.up (Discrete.mk (k.unop.φ.hom.app T.as x.down.as))) ≫
                (f₁.app T).toFunctor.map (k.unop.α T.as x.down.as).inv) ≫
                (γ.hom.as.app T).toNatTrans.app ((W₂.unop.v.app T).toFunctor.obj x) =
              ((η.hom.as.app T).toNatTrans.app
                  (ULift.up (Discrete.mk (k.unop.φ.hom.app T.as x.down.as))) ≫
                (γ.hom.as.app T).toNatTrans.app
                  ((W₁.unop.v.app T).toFunctor.obj
                    (ULift.up (Discrete.mk (k.unop.φ.hom.app T.as x.down.as))))) ≫
                (f₂.app T).toFunctor.map (k.unop.α T.as x.down.as).inv
            exact (Category.assoc _ _ _).trans
              ((congrArg (_ ≫ ·)
                  ((γ.hom.as.app T).toNatTrans.naturality (k.unop.α T.as x.down.as).inv)).trans
                (Category.assoc _ _ _).symm) }
  have mkHom_comp : ∀ {f₁ f₂ : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
      (γ : f₁ ≅ f₂) (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor),
      mkHom γ V ≫ mkHom γ.symm V = 𝟙 _ := by
    intro f₁ f₂ γ V
    ext W ⟨ψ, η⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    apply Iso.ext
    change (η.hom ≫ W.unop.v ◁ γ.hom) ≫ W.unop.v ◁ γ.inv = η.hom
    rw [Category.assoc, ← Bicategory.whiskerLeft_comp, Iso.hom_inv_id,
      Bicategory.whiskerLeft_id]
    exact Category.comp_id _
  let βV : ∀ V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      (sectionPairFunctor f hX hY).obj V ≅ (sectionPairFunctor g hX hY).obj V :=
    fun V =>
      { hom := mkHom α V
        inv := mkHom α.symm V
        hom_inv_id := mkHom_comp α V
        inv_hom_id := mkHom_comp α.symm V }
  refine ⟨NatIso.ofComponents βV ?_, fun V W s => rfl⟩
  intro V V' h
  ext W ⟨ψ, η⟩
  refine Sigma.ext rfl (heq_of_eq ?_)
  apply Iso.ext
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro T
  apply Cat.Hom₂.ext
  ext x
  exact Category.assoc _ _ _

end HodgeAtoms.Stack
