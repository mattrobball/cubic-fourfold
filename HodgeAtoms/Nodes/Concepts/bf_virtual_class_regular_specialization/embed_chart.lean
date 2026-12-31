module

public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsCanonicalDeformationSpecialFibre
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.cone_comparison
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.RefinedGysinGeometry
public import TauCeti.AlgebraicGeometry.NormalCone.Pullback
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.z_chart_formula
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.z_chart_deformation_map
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.z_chart_arrow
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.deformation_cone_map

public section
open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
private theorem specialFibreConeChartArrow
    {B : Scheme.{u}} {D D₀ : StackOver B}
    (F : ClosedSubstack D.X) (F₀ : ClosedSubstack D₀.X)
    {C C₀ T T₀ : Scheme.{u}} {V : StackInGroupoids.{u}}
    (p : C ⟶ C₀) (s : C ⟶ T) (s₀ : C₀ ⟶ T₀) (m : T ⟶ T₀)
    (a : StackInGroupoids.Hom (schemeStack T) D.X)
    (a₀ : StackInGroupoids.Hom (schemeStack T₀) D₀.X)
    (d : StackInGroupoids.Hom D.X D₀.X)
    (c : StackInGroupoids.Hom (schemeStack C) F.toStack)
    (c₀ : StackInGroupoids.Hom (schemeStack C₀) F₀.toStack)
    (e : StackInGroupoids.Hom F.toStack V) (b : StackInGroupoids.Hom V F₀.toStack)
    (hp : p ≫ s₀ = s ≫ m)
    (hm : @Iso _ Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap m).vcomp a₀) (a.vcomp d))
    (hc : @Iso _ Pseudofunctor.StrongTrans.homCategory
      (c.vcomp (F.inclusionOver D).left) ((schemeStackMap s).vcomp a))
    (hc₀ : @Iso _ Pseudofunctor.StrongTrans.homCategory
      (c₀.vcomp (F₀.inclusionOver D₀).left) ((schemeStackMap s₀).vcomp a₀))
    (he : @Iso _ Pseudofunctor.StrongTrans.homCategory
      ((e.vcomp b).vcomp (F₀.inclusionOver D₀).left)
      ((F.inclusionOver D).left.vcomp d))
    : ∃ ξ : (Pseudofunctor.CoGrothendieck.map b).obj (schemePointObject (c.vcomp e)) ⟶
      schemePointObject c₀, ξ.base = p := by
  have insertId {J : Type (u+2)} [Bicategory.{u+1,u+1} J] {A B C E : J}
      (u : A ⟶ B) (v : B ⟶ C) (w : C ⟶ E) {z : A ⟶ E}
      (e : (u ≫ v) ≫ w ≅ z) : (u ≫ v ≫ 𝟙 C) ≫ w ≅ z :=
    Bicategory.whiskerRightIso (Bicategory.whiskerLeftIso u (ρ_ v)) w ≪≫ e
  let I : F₀.toStack.toSchPseudofunctor ⟶ F₀.toStack.toSchPseudofunctor := Pseudofunctor.StrongTrans.id F₀.toStack.toSchPseudofunctor
  exact exists_specialFibreBundleChartArrow (D := D) (D₀ := D₀) (V := V) (V₀ := F₀.toStack)
    F F₀ p s s₀ m a a₀ d c c₀ e b c₀ I I hp hm hc hc₀
    (insertId (J := SchPseudofunctor.{u}) e b (F₀.inclusionOver D₀).left
      (z := (F.inclusionOver D).left.vcomp d) he)
    (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) c₀)
    (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) I)

set_option backward.isDefEq.respectTransparency false in
/-- In compatible deformation charts the embedding into the pulled back
normal bundle is precisely the base-change map of the normal cones. -/
theorem regularSpecialization_embedChart {K : Type} [Field K]
    {Y' Y Z : StackOver (Spec (CommRingCat.of K))}
    {i : StackOver.Hom Y' Y} {g : StackOver.Hom Z Y} {d : ℕ}
    {hW : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i)}
    (G : RefinedGysinGeometry i g d hW) (hsep : dmFiniteTypeProperStacks.IsSeparatedStack Y')
    {T₀ T : Over (Spec (CommRingCat.of K))}
    {t₀ : StackOver.Hom (schemeOverStack T₀) Y} {t : StackOver.Hom (schemeOverStack T) Z}
    {U₀ U : Scheme.{0}} {k₀ : U₀ ⟶ T₀.left} {k : U ⟶ T.left}
    [AlgebraicGeometry.IsClosedImmersion k₀] [AlgebraicGeometry.IsClosedImmersion k]
    {r : T.left ⟶ T₀.left} {h : U ⟶ U₀} (sq : IsPullback k h r k₀)
    (er : @Iso _ Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap r).vcomp t₀.left) (t.left.vcomp g.left)) :
    ∀ (s : k.normalCone ⟶ (Scheme.IdealSheafData.deformationSpace k.ker).left) (s₀ : k₀.normalCone ⟶ (Scheme.IdealSheafData.deformationSpace k₀.ker).left)
      (_ : IsCanonicalDeformationSpecialFibre k s) (_ : IsCanonicalDeformationSpecialFibre k₀ s₀)
      (a : StackInGroupoids.Hom (schemeStack (Scheme.IdealSheafData.deformationSpace k.ker).left) G.deformation.total.X)
      (a₀ : StackInGroupoids.Hom (schemeStack (Scheme.IdealSheafData.deformationSpace k₀.ker).left) G.baseDeformation.total.X)
      (_ : IsTwoCartesian a (schemeStackMap ((Scheme.IdealSheafData.deformationSpace k.ker).hom ≫ (𝔸(PUnit.{1}; T.left) ↘ T.left))) G.deformation.projection.left t.left)
      (_ : a.vcomp G.deformation.parameter = schemeStackMap ((Scheme.IdealSheafData.deformationSpace k.ker).hom ≫ AffineSpace.map PUnit.{1} T.hom))
      (_ : IsTwoCartesian a₀ (schemeStackMap ((Scheme.IdealSheafData.deformationSpace k₀.ker).hom ≫ (𝔸(PUnit.{1}; T₀.left) ↘ T₀.left))) G.baseDeformation.projection.left t₀.left)
      (_ : a₀.vcomp G.baseDeformation.parameter = schemeStackMap ((Scheme.IdealSheafData.deformationSpace k₀.ker).hom ≫ AffineSpace.map PUnit.{1} T₀.hom))
      (c : StackInGroupoids.Hom (schemeStack k.normalCone) G.deformation.zero.toStack)
      (c₀ : StackInGroupoids.Hom (schemeStack k₀.normalCone) G.baseDeformation.zero.toStack)
      (_ : @Iso _ Pseudofunctor.StrongTrans.homCategory
        (c.vcomp (G.deformation.zero.inclusionOver G.deformation.total).left) ((schemeStackMap s).vcomp a))
      (_ : @Iso _ Pseudofunctor.StrongTrans.homCategory
        (c₀.vcomp (G.baseDeformation.zero.inclusionOver G.baseDeformation.total).left) ((schemeStackMap s₀).vcomp a₀))
      (j : StackInGroupoids.Hom (schemeStack U) (StackOver.twoFibreProduct g i).X)
      (j₀ : StackInGroupoids.Hom (schemeStack U₀) Y'.X)
      (_ : IsTwoCartesian c (schemeStackMap k.normalConeToBase) G.deformation.zeroProjection.left j)
      (_ : IsTwoCartesian c₀ (schemeStackMap k₀.normalConeToBase) G.baseDeformation.zeroProjection.left j₀)
      {V : Scheme.{0}} (n : StackInGroupoids.Hom (schemeStack V) G.bundle.total) (v : V ⟶ U)
      (_ : IsTwoCartesian n (schemeStackMap v) G.bundle.proj j),
      ∃ (x : V ⟶ k₀.normalCone) (δ : k.normalCone ⟶ V), IsPullback x v k₀.normalConeToBase h ∧
        δ ≫ x = Scheme.Hom.normalConeToPullback sq ≫ pullback.fst _ _ ∧
        δ ≫ v = k.normalConeToBase ∧ IsTwoCartesian c (schemeStackMap δ) G.embed.left n := by
  intro s s₀ hs hs₀ a a₀ ha pa ha₀ pa₀ c c₀ hc hc₀ j j₀ cj cj₀ V n v hn
  obtain ⟨m, hmp, ⟨hm⟩⟩ := exists_chart_deformationComparison (g := g)
    (t_Y := t₀) (t_Z := t) G.baseDeformation G.deformation G.deformationMap G.deformationParameter G.deformationProjection
    r (schemeChart_over_of_iso g t₀ t r er) ⟨er⟩ (Scheme.IdealSheafData.deformationSpace k₀.ker) (Scheme.IdealSheafData.deformationSpace k.ker) a₀ ha₀ pa₀ a ha pa
  have hp := normalConeToPullback_comp_specialFibre sq m hmp s₀ hs₀ s hs
  obtain ⟨he⟩ := G.embedIsSpecialFibre
  obtain ⟨eq⟩ := G.embedOverCentre
  obtain ⟨ξ, hξ⟩ := specialFibreConeChartArrow (D := G.deformation.total) (D₀ := G.baseDeformation.total)
    (V := G.bundle.total) G.deformation.zero G.baseDeformation.zero _ s s₀ m a a₀ G.deformationMap.left c c₀
    G.embed.left G.toOriginalCone.left hp hm hc hc₀ he
  refine regularSpecialization_coneComparison (C := G.deformation.zero.toStack) (N := G.bundle.total)
    (W := (StackOver.twoFibreProduct g i).X) (D := G.baseDeformation.zero.toStack) (p := G.bundle.proj)
    Y' G.baseCentreDM hsep G.embedClosed eq G.normalIsPullback k cj hn cj₀ h _ ?_ ξ hξ
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pullback.condition).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ h) (Scheme.Hom.normalConeToPullback_snd sq))))
end HodgeAtoms.Stack
