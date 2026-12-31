module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation.coordinates.mixed
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation.coordinates.replace
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_standard_pair.character_lines

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.Stack

theorem trivialActionMixed_schemeCoordinates {K : Type} [Field K] (r : ℕ)
    (F : FppfSliceStack (Spec (CommRingCat.of K)))
    (hF : IsSeparatedDMFiniteType (StackOver.ofSlice F.val F.property.1 F.property.2))
    {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation
      (𝟙 (TauCeti.SplitTorus.groupScheme K (ULift (Fin r)))) F F
      (trivialCoherentAction
        (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme K (ULift (Fin r)))) F.val)
      (𝟙 _) desc)
    (v d : ℤ) (c : ℕ) (hc : d - v < (c : ℤ)) :
    let m := max c 1
    let a := mkStandardStablePair (k := K) (r := r) v d c hc
    let P := Over.mk (AlgebraicGeometry.ProjectiveSpace.toSpec (m-1) K)
    let D := fun _ : ULift.{0} (Fin r) => P
    let B : StackOver (Spec (CommRingCat.of K)) := ⟨schemeStack (∏ᶜ D).left, schemeStackMap (∏ᶜ D).hom⟩
    let T := TauCeti.SplitTorus.groupScheme K (ULift (Fin r))
    let q := stackActionQuotientForget T F (trivialCoherentAction (yonedaGrp.obj T) F.val)
    let X := StackOver.ofSlice F.val F.property.1 F.property.2
    let b := StackOver.twoFibreProductSnd q a.classifying
    let p := StackOver.twoFibreProductFst (toBaseHomL B) (toBaseHomL X)
    let s := StackOver.twoFibreProductSnd (toBaseHomL B) (toBaseHomL X)
    a.pair.dimension = r * m ∧
    ∃ (e : StackOver.Hom (a.mixed q) (StackOver.twoFibreProduct (toBaseHomL B) (toBaseHomL X)))
      (g : a.pair.quotient ≅ ∏ᶜ D),
      e.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (e.left.vcomp s.left) (trivialActionMixedProjection r F hdesc a).left) ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (e.left.vcomp p.left) (b.left.vcomp (schemeStackMap g.hom.left))) ∧
      ∀ i : ULift.{0} (Fin r),
        let E := stackFiniteLocallyFree_pullback a.classifying.left
          (torusCharacterLine (splitTorusOverSpecIso K (ULift.{0} (Fin r))).symm
            (Finsupp.single i 1))
        Nonempty (E.carrier ≅ (stackFiniteLocallyFree_pullback
          (schemeStackMap (g.hom ≫ Pi.π D i).left) (stackProjSpaceO1 K (m-1))).carrier) := by
  intro m a P D B T q X b p s
  obtain ⟨hd, g₀, hlines⟩ := mkStandardStablePair_character_carriers (K := K) r v d c hc
  let A := MvPolynomial.homogeneousSubmodule (ULift.{0} (Fin m)) K
  let P₀ : Over (Spec (CommRingCat.of K)) := Over.mk (Proj.toSpecZero A ≫ Spec.map
    (CommRingCat.ofHom (ProjectiveSpace.degreeZeroEquiv (ULift.{0} (Fin m)) K).symm.toRingHom))
  let D₀ := fun _ : ULift.{0} (Fin r) => P₀
  let u : P₀ ≅ P := standardProjOverIso K m (by omega)
  let g : a.pair.quotient ≅ ∏ᶜ D := g₀ ≪≫ Pi.mapIso (fun _ => u)
  obtain ⟨e₁, h₁, ⟨s₁⟩, ⟨p₁⟩⟩ := trivialActionMixed_equiv_both F hF hdesc a
  obtain ⟨e₂, h₂, ⟨p₂⟩, ⟨s₂⟩⟩ := exists_schemeProduct_equiv_over_iso g X
  let V := StackOver.twoFibreProduct (toBaseHomL B) (toBaseHomL X)
  let e : StackOver.Hom (a.mixed q) V := (show (a.mixed q).toOver ⟶ V.toOver from e₁ ≫ e₂)
  let paste : ∀ {A B C D : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
      (u : A ⟶ B) (v : B ⟶ C) (w : C ⟶ D) (b : B ⟶ D) (a : A ⟶ D),
      (v ≫ w ≅ b) → (u ≫ b ≅ a) → ((u ≫ v) ≫ w ≅ a) :=
    fun u v w b a h j => Bicategory.associator u v w ≪≫ Bicategory.whiskerLeftIso u h ≪≫ j
  let outer : ∀ {A B C D : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
      (u : A ⟶ B) (v : B ⟶ C) (w : C ⟶ D) (a : A ⟶ C),
      (u ≫ v ≅ a) → (u ≫ (v ≫ w) ≅ a ≫ w) :=
    fun u v w a h => (Bicategory.associator u v w).symm ≪≫ Bicategory.whiskerRightIso h w
  refine ⟨hd, e, g, h₁.comp h₂, ⟨?_⟩, ⟨?_⟩, ?_⟩
  · exact paste e₁.left e₂.left s.left _ _ s₂ s₁
  · exact paste e₁.left e₂.left p.left _ _ p₂
      (outer e₁.left _ (schemeStackMap g.hom.left) b.left p₁)
  · intro i E
    have h : (g.hom ≫ Pi.π D i).left = (g₀.hom ≫ Pi.π D₀ i).left ≫ u.hom.left := by
      dsimp only [g, Iso.trans_hom]
      rw [Category.assoc, Pi.mapIso_hom_π, ← Category.assoc, Over.comp_left]
    rw [h]
    exact hlines i

end HodgeAtoms.Stack
