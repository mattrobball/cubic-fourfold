module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_separation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.action_paste
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
set_option quotPrecheck false
local notation "FLF(" X "," M ")" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))) M
local notation "L(" X ")" => DerivedCategory.singleFunctor (DifferentialStackModules X) 0

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
attribute [local instance_reducible] schemeStack
attribute [local irreducible] instCategoryDerivedCategory
seal Sheaf.modulePullback inducedEtaleRingedToposMorphism in
set_option cleanup.letToHave false in
/-- Restrict a translated linearization to the fixed target and separate
the moving directions using its inverse cotangent differential. -/
theorem bigJFixed_translation_separation (Y F : SmoothProjectiveComplexVariety)
    [ModObj (T₀).X Y.over] (i : F.over ⟶ Y.over) [AlgebraicGeometry.IsClosedImmersion i.left]
    {Wt : Finset ℤ} (hWt : 0 ∉ Wt) (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (hV : IsNormalWeightDecomposition Y F i Wt V)
    (t : 𝟙_ (Over S) ⟶ (T₀).X)
    (ht : ∀ j : Wt, (ClosedPointAction.pointsEquiv t).val ^ (j : ℤ) ≠ 1)
    (AX : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    (AF : RelativeDmCotangentPresentation (schemeStackMap F.structureMap))
    {M : DifferentialStackModules (schemeStack Y.scheme)} {N : DifferentialStackModules (schemeStack F.scheme)}
    (hM : FLF(schemeStack Y.scheme,M)) (hN : FLF(schemeStack F.scheme,N)) :
    let sep (T : StackInGroupoids.{0}) {K L : DerivedCategory (DifferentialStackModules T)}
        (r : K ⟶ L) (v : K ⟶ K) := ∃ s : L ⟶ K, s ≫ r = 𝟙 L ∧ v ≫ r = r ∧ s ≫ v = s ∧ IsIso (v - 𝟙 K + r ≫ s)
    let X : StackOver S := ⟨schemeStack Y.scheme, schemeStackMap Y.structureMap⟩
    let _Z : StackOver S := ⟨schemeStack F.scheme, schemeStackMap F.structureMap⟩
    let hX := schemeStack_isDeligneMumford Y.scheme
    let hF := schemeStack_isDeligneMumford F.scheme
    let hS := schemeStack_isDeligneMumford S
    let g := schemeStackMap i.left
    let b := Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor
    let a := (SemiCartesianMonoidalCategory.toUnit Y.over ≫ t) • (𝟙 Y.over)
    let u := schemeStackMap a.left
    ∀ (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := (schemeStack F.scheme).toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor)) (g.vcomp (schemeStackMap Y.structureMap)) ((schemeStackMap F.structureMap).vcomp b))
      (_φX : (L((schemeStack Y.scheme))).obj M ≅ AX.cotangentObject hX hS.isAlgebraicStack)
      (_φF : (L((schemeStack F.scheme))).obj N ≅ AF.cotangentObject hF hS.isAlgebraicStack),
    let δ := (RelativeDmCotangentDescent hX hF hS.isAlgebraicStack hS.isAlgebraicStack
      (schemeStackMap Y.structureMap) (schemeStackMap F.structureMap) g b cell AX AF).val
    ∀ (eu : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := X.X.toSchPseudofunctor)
        (G := (schemeStack S).toSchPseudofunctor)) (u.vcomp X.toBase) (X.toBase.vcomp b)),
    let du := (RelativeDmCotangentDescent hX hX hS.isAlgebraicStack hS.isAlgebraicStack
      X.toBase X.toBase u b eu AX AX).val
    let K := AX.cotangentObject hX hS.isAlgebraicStack
    ∀ {Z : StackInGroupoids.{0}} (hZ : IsDeligneMumford Z)
      (p q : StackInGroupoids.Hom Z (schemeStack Y.scheme))
      (w : StackInGroupoids.Hom (schemeStack Y.scheme) Z)
      (ep : Cell(schemeStack Y.scheme,schemeStack Y.scheme; w.vcomp p,
        𝟙 (schemeStack Y.scheme).toSchPseudofunctor))
      (ea : Cell(schemeStack Y.scheme,schemeStack Y.scheme; w.vcomp q,u))
      (θ : (dmStackDerivedPullback p hX hZ).obj K ≅ (dmStackDerivedPullback q hX hZ).obj K),
      (dmEtaleDerivedTriangleComparison q w u ea hZ hX hX).hom.app K ≫ du =
        (dmStackDerivedPullback w hZ hX).map θ.inv ≫
        (dmEtaleDerivedTriangleComparison p w (𝟙 (schemeStack Y.scheme).toSchPseudofunctor) ep hZ hX hX).hom.app K ≫
        (dmDerivedPullbackIdentityIso (schemeStack Y.scheme) hX).hom.app K →
    let k := g.vcomp w
    ∃ (β : Cell(schemeStack F.scheme,schemeStack Y.scheme;k.vcomp p,g))
      (gamma : Cell(schemeStack F.scheme,schemeStack Y.scheme;k.vcomp q,g)),
    let actIso := (dmEtaleDerivedTriangleComparison p k g β hZ hX hF).symm.app K ≪≫
      (dmStackDerivedPullback k hZ hF).mapIso θ ≪≫
      (dmEtaleDerivedTriangleComparison q k g gamma hZ hX hF).app K
    sep (schemeStack F.scheme) δ actIso.inv := by
  intro sep X Z₀ hX hF hS g b a u cell φX φF δ eu du K Z hZ p q w ep ea θ hd k
  obtain ⟨_,_,ha,_⟩ := bigJFixed_cotangentSection Y F i hWt V hV t ht AX AF hM hN cell φX φF
  let β := Bicategory.associator (B := SchPseudofunctor.{0}) g w p ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g ep ≪≫
    Bicategory.rightUnitor (B := SchPseudofunctor.{0}) g
  let gamma := Bicategory.associator (B := SchPseudofunctor.{0}) g w q ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g ea ≪≫ eqToIso ha.symm
  refine ⟨β,gamma,?_⟩
  have he := bigJFixed_action_paste hX hF hZ p q w u g k ep ea ha (Iso.refl _) β gamma K θ du hd
  have hs := bigJFixed_target_separation Y F i hWt V hV t ht AX AF hM hN cell φX φF ha eu
  dsimp only [Iso.trans_inv, Iso.app_inv, Iso.symm_inv, CategoryTheory.Functor.mapIso_inv]
  rw [Category.assoc]
  exact (congrArg (sep (schemeStack F.scheme) δ) he).mpr hs
end HodgeAtoms
