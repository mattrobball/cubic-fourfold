module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation.coordinates.mixed
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation.coordinates.replace
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_standard_pair.character_lines

public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation.coordinates.scheme
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation.coordinates.tower.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.two_iso
import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.Stack

theorem trivialActionMixed_tower_lines {K : Type} [Field K] (r : ℕ)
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
    let T := TauCeti.SplitTorus.groupScheme K (ULift (Fin r))
    let q := stackActionQuotientForget T F (trivialCoherentAction (yonedaGrp.obj T) F.val)
    let X := StackOver.ofSlice F.val F.property.1 F.property.2
    let Y := projProductIter K (List.replicate r (m-1)) X
    a.pair.dimension = r * m ∧
    ∃ e : StackOver.Hom (a.mixed q) Y,
      e.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (e.left.vcomp (projProductIter_proj K (List.replicate r (m-1)) X).left)
        (trivialActionMixedProjection r F hdesc a).left) ∧
      ∀ i : Fin r,
        let E := torusCharacterLine (splitTorusOverSpecIso K (ULift.{0} (Fin r))).symm
          (Finsupp.single (ULift.up i) 1)
        Nonempty ((stackFiniteLocallyFree_pullback e.left (stackFiniteLocallyFree_pullback
          (projProductIter_coordinate K (m-1) r X i).left (stackProjSpaceO1 K (m-1)))).carrier ≅
          (stackFiniteLocallyFree_pullback (a.toQuotient q).left
            (stackFiniteLocallyFree_pullback q.left E)).carrier) := by
  intro m a T q X Y
  let P := Over.mk (AlgebraicGeometry.ProjectiveSpace.toSpec (m-1) K)
  let D := fun _ : ULift.{0} (Fin r) => P
  let b := StackOver.twoFibreProductSnd q a.classifying
  obtain ⟨hd, u, g, hu, ⟨us⟩, ⟨up⟩, lines⟩ :=
    trivialActionMixed_schemeCoordinates r F hF hdesc v d c hc
  obtain ⟨w, hw, ⟨ws⟩, wc⟩ := exists_projectiveCoordinates_equiv K (m-1) X r
  let e : StackOver.Hom (a.mixed q) Y := (show (a.mixed q).toOver ⟶ Y.toOver from u ≫ w)
  let paste : ∀ {A B C D : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
      (u : A ⟶ B) (v : B ⟶ C) (w : C ⟶ D) (b : B ⟶ D) (a : A ⟶ D),
      (v ≫ w ≅ b) → (u ≫ b ≅ a) → ((u ≫ v) ≫ w ≅ a) :=
    fun u v w b a h j => Bicategory.associator u v w ≪≫ Bicategory.whiskerLeftIso u h ≪≫ j
  let middle : ∀ {A B C D E : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
      (u : A ⟶ B) (v : B ⟶ C) (w : C ⟶ D) (s : A ⟶ E) (t : E ⟶ C) (z : E ⟶ D),
      (u ≫ v ≅ s ≫ t) → (t ≫ w ≅ z) → (u ≫ (v ≫ w) ≅ s ≫ z) :=
    fun u v w s t z h j => (Bicategory.associator u v w).symm ≪≫
      Bicategory.whiskerRightIso h w ≪≫ Bicategory.associator s t w ≪≫ Bicategory.whiskerLeftIso s j
  let liftIso : ∀ {U V : StackInGroupoids.{0}} (f : StackInGroupoids.Hom U V)
      (L M : StackFiniteLocallyFreeModule V), (L.carrier ≅ M.carrier) →
      ((stackFiniteLocallyFree_pullback f L).carrier ≅
        (stackFiniteLocallyFree_pullback f M).carrier) := by
    intro U V f L M h
    let R := (TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf V.toSchPseudofunctor V.isGroupoid)).obj
    exact (SheafOfModules.forget _).preimageIso
      ((PresheafOfModules.pushforward₀ (Pseudofunctor.CoGrothendieck.map f) R).mapIso
        ((SheafOfModules.forget _).mapIso h))
  refine ⟨hd, e, hu.comp hw, ⟨?_⟩, ?_⟩
  · exact paste u.left w.left _ _ _ ws us
  intro i E
  obtain ⟨wi⟩ := wc i
  let j := projProductIter_coordinate K (m-1) r X i
  let z := schemeStackMap (g.hom ≫ Pi.π D (ULift.up i)).left
  let O := stackProjSpaceO1 K (m-1)
  have cell : @Iso _ Pseudofunctor.StrongTrans.homCategory
      (e.left.vcomp j.left) (b.left.vcomp z) := by
    dsimp only [z]
    rw [Over.comp_left g.hom (Pi.π D (ULift.up i)), schemeStackMap_comp_eq]
    exact paste u.left w.left j.left _ _ wi
      (middle u.left _ (schemeStackMap (Pi.π D (ULift.up i)).left) b.left
        (schemeStackMap g.hom.left) _ up (Iso.refl _))
  obtain ⟨i₁⟩ := stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso
    e.left j.left (b.left.vcomp z) cell O
  obtain ⟨i₂⟩ := stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso
    b.left z (b.left.vcomp z) (Iso.refl _) O
  let i₃ := liftIso b.left (stackFiniteLocallyFree_pullback z O)
    (stackFiniteLocallyFree_pullback a.classifying.left E) (lines (ULift.up i)).some.symm
  obtain ⟨i₄⟩ := stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso
    b.left a.classifying.left (b.left.vcomp a.classifying.left) (Iso.refl _) E
  obtain ⟨i₅⟩ := stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso
    (a.toQuotient q).left q.left (b.left.vcomp a.classifying.left)
    (TauCeti.Stack.twoFiberProduct.iso _ _) E
  exact ⟨i₁ ≪≫ i₂.symm ≪≫ i₃ ≪≫ i₄ ≪≫ i₅.symm⟩

end HodgeAtoms.Stack
