module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_coherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_two_morphism_comparison_hom_app

@[expose] public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- The canonical comparison of ringed étale topoi induced by an invertible 2-cell between
morphisms of Deligne–Mumford stacks. -/
@[blueprint "etale_ringed_topos_two_cell_iso"]
def etaleRingedToposTwoCellIso
    {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {f g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (α : f ≅ g) :
    Sheaf.RingedToposMorphism.Iso
      (inducedEtaleRingedToposMorphism f hX hY)
      (inducedEtaleRingedToposMorphism g hX hY) := by
  let mapCell : ∀ {f₁ f₂ : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
      (_γ : f₁ ≅ f₂)
      (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor),
      (sectionPairFunctor f₁ hX hY).obj V ⟶ (sectionPairFunctor f₂ hX hY).obj V :=
    fun {f₁ f₂} γ V =>
      ObjectProperty.homMk
        { app W := TypeCat.ofHom fun s =>
            ⟨s.1, s.2 ≪≫ Bicategory.whiskerLeftIso W.unop.v γ⟩
          naturality W W' k := by
            ext ⟨φ, η⟩
            refine Sigma.ext rfl (heq_of_eq ?_)
            apply Iso.ext
            apply Pseudofunctor.StrongTrans.homCategory.ext
            intro T
            apply Cat.Hom₂.ext
            ext x
            rcases x with ⟨⟨x⟩⟩
            change (((η.hom.as.app T).toNatTrans.app
                (ULift.up (Discrete.mk (k.unop.φ.hom.app T.as x))) ≫
              (f₁.app T).toFunctor.map (k.unop.α T.as x).inv) ≫
                (γ.hom.as.app T).toNatTrans.app
                  ((W'.unop.v.app T).toFunctor.obj (ULift.up (Discrete.mk x)))) =
              (((η.hom.as.app T).toNatTrans.app
                (ULift.up (Discrete.mk (k.unop.φ.hom.app T.as x))) ≫
                (γ.hom.as.app T).toNatTrans.app
                  ((W.unop.v.app T).toFunctor.obj
                    (ULift.up (Discrete.mk (k.unop.φ.hom.app T.as x))))) ≫
              (f₂.app T).toFunctor.map (k.unop.α T.as x).inv)
            exact (Category.assoc _ _ _).trans
              ((congrArg (_ ≫ ·)
                  ((γ.hom.as.app T).toNatTrans.naturality (k.unop.α T.as x).inv)).trans
                (Category.assoc _ _ _).symm) }
  let β : sectionPairFunctor f hX hY ≅ sectionPairFunctor g hX hY :=
    NatIso.ofComponents
      (fun V =>
        { hom := mapCell α V
          inv := mapCell α.symm V
          hom_inv_id := by
            ext W ⟨φ, η⟩
            refine Sigma.ext rfl (heq_of_eq ?_)
            apply Iso.ext
            apply Pseudofunctor.StrongTrans.homCategory.ext
            intro T
            apply Cat.Hom₂.ext
            ext x
            have hinv : (α.hom.as.app T).toNatTrans.app ((W.unop.v.app T).toFunctor.obj x) ≫
                (α.inv.as.app T).toNatTrans.app ((W.unop.v.app T).toFunctor.obj x) = 𝟙 _ :=
              congrArg (fun m => (m.as.app T).toNatTrans.app ((W.unop.v.app T).toFunctor.obj x))
                α.hom_inv_id
            change ((η.hom.as.app T).toNatTrans.app x ≫
                (α.hom.as.app T).toNatTrans.app ((W.unop.v.app T).toFunctor.obj x)) ≫
                (α.inv.as.app T).toNatTrans.app ((W.unop.v.app T).toFunctor.obj x) =
              (η.hom.as.app T).toNatTrans.app x
            exact (Category.assoc _ _ _).trans
              ((congrArg (_ ≫ ·) hinv).trans (Category.comp_id _))
          inv_hom_id := by
            ext W ⟨φ, η⟩
            refine Sigma.ext rfl (heq_of_eq ?_)
            apply Iso.ext
            apply Pseudofunctor.StrongTrans.homCategory.ext
            intro T
            apply Cat.Hom₂.ext
            ext x
            have hinv : (α.inv.as.app T).toNatTrans.app ((W.unop.v.app T).toFunctor.obj x) ≫
                (α.hom.as.app T).toNatTrans.app ((W.unop.v.app T).toFunctor.obj x) = 𝟙 _ :=
              congrArg (fun m => (m.as.app T).toNatTrans.app ((W.unop.v.app T).toFunctor.obj x))
                α.inv_hom_id
            change ((η.hom.as.app T).toNatTrans.app x ≫
                (α.inv.as.app T).toNatTrans.app ((W.unop.v.app T).toFunctor.obj x)) ≫
                (α.hom.as.app T).toNatTrans.app ((W.unop.v.app T).toFunctor.obj x) =
              (η.hom.as.app T).toNatTrans.app x
            exact (Category.assoc _ _ _).trans
              ((congrArg (_ ≫ ·) hinv).trans (Category.comp_id _)) })
      (fun {V V'} h => by
        ext W ⟨φ, η⟩
        refine Sigma.ext rfl (heq_of_eq ?_)
        apply Iso.ext
        apply Pseudofunctor.StrongTrans.homCategory.ext
        intro T
        apply Cat.Hom₂.ext
        ext x
        exact Category.assoc _ _ _)
  let a : (inducedEtaleRingedToposMorphism f hX hY).geometric.L ≅
      (inducedEtaleRingedToposMorphism g hX hY).geometric.L :=
    Functor.isoWhiskerLeft
      (sheafToPresheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)))
      (uliftYoneda.{u + 1}.lan.mapIso β)
  refine Sheaf.RingedToposMorphism.Iso.mk (Sheaf.RingedToposMorphism.geometricIsoFromInverseImage a) ?_
  obtain ⟨e, β', hβ', he⟩ := etaleRingedToposCoherence.2.2 hX hY α
  have hβ_eq : β' = β := by
    apply Iso.ext
    apply NatTrans.ext
    funext V
    ext W s
    exact hβ' V W.unop s
  have ha_eq : e.toGeometricIso.alpha = a := he.trans (by rw [hβ_eq]; rfl)
  have hcomp :
      (Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison
        (Sheaf.RingedToposMorphism.geometricIsoFromInverseImage a)).hom.app
        (structureSheafCommRing X.toSchPseudofunctor) =
      (Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison e.toGeometricIso).hom.app
        (structureSheafCommRing X.toSchPseudofunctor) := by
    rw [Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison_hom_app,
      Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison_hom_app]
    rw [ha_eq]
    rfl
  rw [hcomp]
  exact e.structureMap_compat

end HodgeAtoms.Stack
