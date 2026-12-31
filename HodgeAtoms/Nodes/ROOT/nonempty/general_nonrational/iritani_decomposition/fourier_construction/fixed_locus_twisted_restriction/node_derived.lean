module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.action_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_single
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_scalar
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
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
local notation "wt" => Fin 1 →₀ ℤ
local notation "idx" χ:max j:max => Finsupp.embDomain
  (Equiv.ulift.toEmbedding : ULift.{0} (Fin 1) ↪ Fin 1) (-((j : ℤ) • χ))

attribute [local instance_reducible] schemeStack
attribute [local irreducible] instCategoryDerivedCategory
seal Sheaf.modulePullback inducedEtaleRingedToposMorphism in
set_option cleanup.letToHave false in
/-- The moving spectrum of the pulled cotangent translation in the derived category. -/
theorem bigJFixed_node_derived (Y F : SmoothProjectiveComplexVariety)
    [ModObj (T₀).X Y.over] (i : F.over ⟶ Y.over) [AlgebraicGeometry.IsClosedImmersion i.left]
    {Wt : Finset ℤ} (hWt : 0 ∉ Wt) (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (hV : IsNormalWeightDecomposition Y F i Wt V)
    (t : 𝟙_ (Over S) ⟶ (T₀).X)
    (ht : ∀ j : Wt, (ClosedPointAction.pointsEquiv t).val ^ (j : ℤ) ≠ 1)
    (χ : ULift.{0} (Fin 1) →₀ ℤ) (hχ : χ ≠ 0)
    (ht2 : (ClosedPointAction.pointsEquiv t).val = (2 : ℂ) ^ (χ ⟨0⟩))
    (AX : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    (AF : RelativeDmCotangentPresentation (schemeStackMap F.structureMap))
    {M : DifferentialStackModules (schemeStack Y.scheme)} {N : DifferentialStackModules (schemeStack F.scheme)}
    (hM : FLF(schemeStack Y.scheme,M)) (hN : FLF(schemeStack F.scheme,N)) :
    ∀ (z : Over.mk (𝟙 S) ⟶ (splitTorusOver S (ULift.{0} (Fin 1))).X),
      (∀ v : Fin 1 → ℤ, (Scheme.Γ.map z.left.op) (splitTorusMonomial S v) =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ v 0)) →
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
    let A := (dmStackDerivedPullback g hX hF).obj K
    let x := fun v : wt => derivedUnitAction (Z := schemeStack F.scheme)
      (dmMonomialEndo ((schemeStackMap F.structureMap).vcomp (schemeStackMap z.left)) v) A
    (∀ j : Wt, ∃ P : Retract ((L((schemeStack F.scheme))).obj
      ((normalChartEtaleModule F.scheme).obj (V j).dual.obj)) A,
      bigJFixed_spectral_retract (actIso.hom - x (idx χ j)) P) ∧
    ∀ v : wt, v ≠ 0 → v ∉ Set.range (fun j : Wt => idx χ j) → IsIso (actIso.hom - x v) := by
  intro z hz X Z₀ hX hF hS g b a u cell φX φF eu du K Z hZ p q w ep ea θ hd k
  obtain ⟨_,_,ha,_⟩ := bigJFixed_cotangentSection Y F i hWt V hV t ht AX AF hM hN cell φX φF
  let β := Bicategory.associator (B := SchPseudofunctor.{0}) g w p ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g ep ≪≫
    Bicategory.rightUnitor (B := SchPseudofunctor.{0}) g
  let gamma := Bicategory.associator (B := SchPseudofunctor.{0}) g w q ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g ea ≪≫ eqToIso ha.symm
  refine ⟨β,gamma,?_⟩
  have he := bigJFixed_action_paste hX hF hZ p q w u g k ep ea ha (Iso.refl _) β gamma K θ du hd
  intro actIso A x
  let H := DerivedCategory.homologyFunctor (DifferentialStackModules (schemeStack F.scheme)) 0
  refine Nonempty.elim (bigJFixed_pullSingle hX hF g M hM) fun e₀ => ?_
  let e := ((dmStackDerivedPullback g hX hF).mapIso φX).symm ≪≫ e₀
  let lift := fun (T : StackInGroupoids.{0}) =>
    @bigJFixed_spectral_single (DifferentialStackModules T) _ _ (smallEtaleHasDerivedCategory T)
  refine @lift (schemeStack F.scheme) _ _ e _ _ _ (fun j : Wt => idx χ j)
    (fun j => (normalChartEtaleModule F.scheme).obj (V j).dual.obj) (fun v => actIso.hom - x v) ?_
  have hi : (H.mapIso actIso).inv = H.map
      ((dmEtaleDerivedTwoMorphism hX hF (eqToIso ha) ≪≫ dmDerivedPullbackCompIso u g hX hX hF).hom.app K ≫
         (dmStackDerivedPullback g hX hF).map du) := by
    apply congrArg H.map
    dsimp only [actIso,Iso.trans_inv,Iso.app_inv,Iso.symm_inv,CategoryTheory.Functor.mapIso_inv]
    rw [Category.assoc]
    exact he
  have hv := bigJFixed_node_weights Y F i hWt V hV t ht χ hχ ht2 AX AF hM hN cell φX φF ha eu
    (H.mapIso actIso) hi (fun v => H.map (x v)) (bigJFixed_node_scalar Z₀ z hz A)
  simp only [Functor.map_sub]
  exact hv
end HodgeAtoms.Stack
