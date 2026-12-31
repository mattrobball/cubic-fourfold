module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.smooth_derived_restriction_two_iso
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_derived_restriction_composition
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.restriction_face_laws

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- A multiplicative label gives the action cocycle for any action whose
action map agrees with the projection. -/
theorem actionGroupoidCocycle_of_restriction {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {X Z : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (hX : IsDeligneMumford X)
    (hP : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hW : IsDeligneMumford (tripDom (G := G) toBase))
    [HasDerivedCategory.{u + 1} (DifferentialStackModules X)]
    [HasDerivedCategory.{u + 1} (DifferentialStackModules (groupSchemeActionProduct G ⟨X, toBase⟩).X)]
    [HasDerivedCategory.{u + 1} (DifferentialStackModules (tripDom (G := G) toBase))]
    (q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hq : IsRepresentableWith (HoldsViaSome @Smooth) q) :
    let P := (groupSchemeActionProduct G ⟨X, toBase⟩).X
    let W := tripDom (G := G) toBase
    let p : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
      groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩
    let d₀ : W.toSchPseudofunctor ⟶ P.toSchPseudofunctor := action.faceDrop
    let d₁ : W.toSchPseudofunctor ⟶ P.toSchPseudofunctor := action.mulWhisker
    let d₂ : W.toSchPseudofunctor ⟶ P.toSchPseudofunctor := action.assoc.vcomp action.actWhisker
    ∀ (hpq : IsRepresentableWith (HoldsViaSome @Smooth) (p ≫ q))
      (e : action.smul = p) (hd : d₀ ≫ action.smul = d₂ ≫ p)
      (π : W.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (hπ : IsRepresentableWith (HoldsViaSome @Smooth) π)
      (e₀ : d₀ ≫ p = π) (e₁ : d₁ ≫ p = π) (e₂ : d₂ ≫ p = π)
      (label : (p ≫ q) ≅ (p ≫ q)),
      (let πY := π
       let σ : ∀ (d : W.toSchPseudofunctor ⟶ P.toSchPseudofunctor) (_ : d ≫ p = πY),
           (πY ≫ q) ≅ (d ≫ (p ≫ q)) :=
         fun d h => eqToIso (congrArg (· ≫ q) h.symm) ≪≫ Bicategory.associator d p q
       let τ : ∀ (d : W.toSchPseudofunctor ⟶ P.toSchPseudofunctor) (_ : d ≫ p = πY),
           (πY ≫ q) ≅ (πY ≫ q) :=
         fun d h => σ d h ≪≫ Bicategory.whiskerLeftIso d label ≪≫ (σ d h).symm
       τ d₁ e₁ = τ d₂ e₂ ≪≫ τ d₀ e₀) →
      ∀ E : (chartQcDerivedSubcategory Z.toSchPseudofunctor @Smooth).FullSubcategory,
        let K := (smoothAtlasDerivedRestriction q hq hX).obj E.obj
        let L := dmStackDerivedPullback p hX hP
        let κ := smoothDerivedRestrictionComposition p q hq hpq hX hP
        ∀ (α : L.obj K ≅ L.obj K),
          α.hom ≫ κ.app E.obj = κ.app E.obj ≫
            (smoothDerivedRestrictionTwoIso hpq hpq hP label).hom.app E.obj →
          let β := α ≪≫ (dmStackDerivedPullbackEqualityAppIso action.smul p e hX hP K).symm
          (dmStackDerivedPullback d₁ hP hW).mapIso β =
            actionGroupoidCocycleIso S G hX action K hP inferInstance hW inferInstance hd β := by
  intro P W p d₀ d₁ d₂ hpq e hd π hπ e₀ e₁ e₂ label hc E K L κ α ht β
  rw [actionGroupoidCocycleIso_eq]
  exact smoothDerivedRestriction_face_cocycle (a := action.smul)
    (d₀ := d₀) (d₁ := d₁) (d₂ := d₂) p q hq hpq hX hP hW E label α ht e
    (e₁.trans e₀.symm) hd action.mul_smul.symm π hπ e₀ e₁ e₂ hc

end HodgeAtoms
