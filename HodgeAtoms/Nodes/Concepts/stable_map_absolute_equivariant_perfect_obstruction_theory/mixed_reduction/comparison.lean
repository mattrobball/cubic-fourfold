module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.marked
import HodgeAtoms.Nodes.Concepts.good_pair_principal_cover_classified

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.transfer.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.rigid
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.reflect
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.cover
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local instance 2000] SheafOfModules.instAbelian
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

/-- The three sides of a relative comparison. The two sources are marked
on the same overlap. No projection between them is part of the data. -/
def MixedArrowComparison {r : ℕ} {v dim : ℤ}
    {Q : StackOver (Spec (CommRingCat.of ℂ))}
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin r)))) (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))))
    (a : EdidinGrahamStablePair (K := ℂ) r v dim)
    {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
    (act : DmStackGroupAction (G := G) X.X X.toBase)
    (hX : IsDeligneMumford X.X)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    (ht : IsDeligneMumford (tripDom (G := G) X.toBase))
    {W' E' L' K' : DerivedCategory (DifferentialStackModules X.X)}
    (dW : EquivariantActionGroupoidDescent S G hX act W' hGX (smallEtaleHasDerivedCategory _)
      ht (smallEtaleHasDerivedCategory _))
    (dE : EquivariantActionGroupoidDescent S G hX act E' hGX (smallEtaleHasDerivedCategory _)
      ht (smallEtaleHasDerivedCategory _))
    (u' : W' ⟶ L') (φ' : E' ⟶ K') (b' : L' ⟶ K')
    (hZ : IsDeligneMumford (a.mixed q).X)
    {W E L K : DerivedCategory (DifferentialStackModules (a.mixed q).X)}
    (u : W ⟶ L) (φ : E ⟶ K) (b : L ⟶ K) : Prop :=
  IsDmSmallQcoh hZ E ∧ IsDmSmallQcoh hZ K ∧
  ∃ (p : StackInGroupoids.Hom (a.principalCover q).X X.X)
    (_ : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) p)
    (hP : IsDeligneMumford (a.principalCover q).X)
    (O : DmTorsorActionOverlap (a.principalProjection q).left p act),
    let c := (a.principalProjection q).left
    let F := dmStackDerivedPullback c hZ hP
    let A := dmStackDerivedPullback p hX hP
    ∃ (j : F.obj W ≅ A.obj W') (e : F.obj E ≅ A.obj E')
      (l : F.obj L ≅ A.obj L') (k : F.obj K ≅ A.obj K'),
    DmEquivariantTorsorObjectMarking c p act O hX hP hZ hGX ht j dW ∧
    DmEquivariantTorsorObjectMarking c p act O hX hP hZ hGX ht e dE ∧
    F.map u ≫ l.hom = j.hom ≫ A.map u' ∧
    F.map φ ≫ k.hom = e.hom ≫ A.map φ' ∧
    F.map b ≫ k.hom = l.hom ≫ A.map b'

/-- Given the fourth side on the original stack, the three comparisons
determine a distinguished fibre locally on the principal cover. -/
theorem markedTestStage_local {r : ℕ} {v dim : ℤ}
    {Q : StackOver (Spec (CommRingCat.of ℂ))}
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin r)))) (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))))
    (a : EdidinGrahamStablePair (K := ℂ) r v dim)
    {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
    (act : DmStackGroupAction (G := G) X.X X.toBase)
    (hX : IsDeligneMumford X.X)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    (ht : IsDeligneMumford (tripDom (G := G) X.toBase))
    {W' E' L' K' : DerivedCategory (DifferentialStackModules X.X)}
    (dW : EquivariantActionGroupoidDescent S G hX act W' hGX (smallEtaleHasDerivedCategory _)
      ht (smallEtaleHasDerivedCategory _))
    (dE : EquivariantActionGroupoidDescent S G hX act E' hGX (smallEtaleHasDerivedCategory _)
      ht (smallEtaleHasDerivedCategory _))
    (u' : W' ⟶ L') (φ' : E' ⟶ K') (b' : L' ⟶ K')
    (hZ : IsDeligneMumford (a.mixed q).X)
    {W E L K : DerivedCategory (DifferentialStackModules (a.mixed q).X)}
    (u : W ⟶ L) (φ : E ⟶ K) (b : L ⟶ K)
    (comp : MixedArrowComparison q a act hX hGX ht dW dE u' φ' b' hZ u φ b)
    (i' : W' ⟶ E') (hi : IsEquivariantDerivedHom hX act dW dE i')
    (δ : K' ⟶ W'⟦(1 : ℤ)⟧)
    (hd : Triangle.mk (biprod.lift i' u') (biprod.desc φ' (-b')) δ ∈ distTriang _)
    (hm : ∀ n : ℤ, Mono ((DerivedCategory.homologyFunctor _ n).map (biprod.lift i' u'))) :
    MixedLocalFibre hZ u φ b := by
  obtain ⟨hE, hK, p, hp, hP, O, j, e, l, k, hw, he, hu, hφ, hb⟩ := comp
  have hs := goodPairPrincipalProjection_smoothSurjective a q hP hZ
  let U := a.pair.torsorObject
  have h : IsRepresentableWith (HoldsViaSome @Surjective) (a.principalProjection q).left :=
    twoFiberProductFst_isRepresentableWith_gen (StackOver.twoFibreProductSnd q a.classifying).left
      (schemeStackMap U.π.left) (fun _ => inferInstance) (fun _ => inferInstance)
      (schemeStackMap_of_stableUnderBaseChange (@Surjective) U.π.left U.isTorsor.isSurjective)
  have hr : IsRepresentableWith (fun _ _ _ => True) (a.principalProjection q).left :=
    ⟨h.1, h.2.1, fun T t => ⟨(h.2.2 T t).choose, trivial⟩⟩
  exact MixedLocalFibre_of_marked q a p act O hX hP hZ hGX ht u φ b hE hK dW dE i' u' φ' b'
    hi δ hd j e l k hw he hu hφ hb
    (fun g => smoothSurjectivePullbackReflectsIso _ hZ hP hr hs g)
    (dmPullbackFibreRigid p hX hP hp i' u' hm)

end HodgeAtoms
