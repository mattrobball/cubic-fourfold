module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmCotangentPresentationIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.dm_cotangent_presentation_iso_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes.descent_transport

public section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

private theorem identityPasteCompat {𝓑 : Type (u + 2)} [Bicategory 𝓑]
    {Q X V S : 𝓑} {r : Q ⟶ X} {v : V ⟶ S} {f : X ⟶ S} {pQ : Q ⟶ V}
    (c : r ≫ f ≅ pQ ≫ v) :
    Bicategory.whiskerRightIso (λ_ r).symm f ≪≫
        (α_ (𝟙 Q) r f ≪≫ Bicategory.whiskerLeftIso (𝟙 Q) c ≪≫ (α_ (𝟙 Q) pQ v).symm ≪≫
          Bicategory.whiskerRightIso (λ_ pQ ≪≫ (ρ_ pQ).symm) v ≪≫ α_ pQ (𝟙 V) v) =
      c ≪≫ Bicategory.whiskerLeftIso pQ (λ_ v).symm := by
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_hom]
  bicategory

set_option backward.isDefEq.respectTransparency false in
/-- The descended comparison into a chart, read through the presentation isomorphism of the
chart, does not depend on the presentation of the chart. -/
@[blueprint "cotangent_descent_presentation_independent"]
theorem cotangentDescentPresentationIndependent
    {X S Q V : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hQ : IsDeligneMumford Q)
    (hS : IsAlgebraicStack S) (hV : IsDeligneMumford V)
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {pQ : Q.toSchPseudofunctor ⟶ V.toSchPseudofunctor}
    {r : Q.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {v : V.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (c : r ≫ f ≅ pQ ≫ v)
    (A : RelativeDmCotangentPresentation f) (B₁ B₂ : RelativeDmCotangentPresentation pQ)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing Q.toSchPseudofunctor)))] :
    (RelativeDmCotangentDescent hX hQ hS hV.isAlgebraicStack f pQ r v c A B₁).val ≫
        (dmCotangentPresentationIso hQ hV pQ B₁).inv =
      (RelativeDmCotangentDescent hX hQ hS hV.isAlgebraicStack f pQ r v c A B₂).val ≫
        (dmCotangentPresentationIso hQ hV pQ B₂).inv := by
  let idQ : Q.toSchPseudofunctor ⟶ Q.toSchPseudofunctor := 𝟙 _
  let idV : V.toSchPseudofunctor ⟶ V.toSchPseudofunctor := 𝟙 _
  let ce : idQ ≫ pQ ≅ pQ ≫ idV := λ_ pQ ≪≫ (ρ_ pQ).symm
  have key : ∀ B : RelativeDmCotangentPresentation pQ,
      (RelativeDmCotangentDescent hX hQ hS hV.isAlgebraicStack f pQ r v c A B).val ≫
          (dmCotangentPresentationIso hQ hV pQ B).inv =
        (dmEtaleDerivedTwoMorphism hX hQ (λ_ r).symm).hom.app (A.cotangentObject hX hS) ≫
          (dmDerivedPullbackCompIso r idQ hX hQ hQ).hom.app (A.cotangentObject hX hS) ≫
          (dmStackDerivedPullback idQ hQ hQ).map
            (RelativeDmCotangentDescent hX hQ hS hV.isAlgebraicStack f pQ r v c A B₁).val ≫
          (RelativeDmCotangentDescent hQ hQ hV.isAlgebraicStack hV.isAlgebraicStack
              pQ pQ idQ idV ce B₁ B).val ≫
          (dmCotangentPresentationIso hQ hV pQ B).inv := by
    intro B
    have hp := (relativeDmCotangent_pasting hX hQ hQ hS hV.isAlgebraicStack hV.isAlgebraicStack
      r v idQ idV c ce A B₁ B).2.1
    have ht := cotangentDescentTwoCellTransport hX hQ hS hV.isAlgebraicStack
      (λ_ r).symm (λ_ v).symm c _ (identityPasteCompat (𝓑 := SchPseudofunctor.{u}) c) A B
    have ht' := ((Iso.eq_inv_comp ((dmEtaleDerivedTwoMorphism hX hQ (λ_ r).symm).app
      (A.cotangentObject hX hS))).mp ht).symm
    refine (congrArg (· ≫ (dmCotangentPresentationIso hQ hV pQ B).inv) ht').trans ?_
    simp only [Iso.app_hom, Category.assoc]
    exact congrArg (fun z => (dmEtaleDerivedTwoMorphism hX hQ (λ_ r).symm).hom.app
      (A.cotangentObject hX hS) ≫ z ≫ (dmCotangentPresentationIso hQ hV pQ B).inv) hp |>.trans
        (by simp only [Category.assoc])
  have hn : ∀ B : RelativeDmCotangentPresentation pQ,
      (RelativeDmCotangentDescent hQ hQ hV.isAlgebraicStack hV.isAlgebraicStack
          pQ pQ idQ idV ce B₁ B).val ≫ (dmCotangentPresentationIso hQ hV pQ B).inv =
      (RelativeDmCotangentDescent hQ hQ hV.isAlgebraicStack hV.isAlgebraicStack
          pQ pQ idQ idV ce B₁ B₁).val ≫ (dmCotangentPresentationIso hQ hV pQ B₁).inv := by
    intro B
    have h1 := dmCotangentPresentationIso_naturality hQ hV hQ hV (g := idQ) (g' := idQ)
      (h := idV) (Iso.refl _) ce B₁ B
    have h2 := dmCotangentPresentationIso_naturality hQ hV hQ hV (g := idQ) (g' := idQ)
      (h := idV) (Iso.refl _) ce B₁ B₁
    have h3 := h1.trans h2.symm
    rw [cancel_epi, cancel_epi] at h3
    exact h3
  rw [key B₁, key B₂, hn B₂]

end HodgeAtoms.Stack
