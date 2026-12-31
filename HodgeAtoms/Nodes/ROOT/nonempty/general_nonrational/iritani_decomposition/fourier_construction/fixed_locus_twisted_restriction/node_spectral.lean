module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.action_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_linearized
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_invert
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.translation_separation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.scheme_stack_two_cell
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
attribute [local instance_reducible] schemeStack
attribute [local irreducible] instCategoryDerivedCategory
seal Sheaf.modulePullback inducedEtaleRingedToposMorphism in
set_option cleanup.letToHave false in
/-- The direct translation has the normal character images and the fixed summand given by cotangent descent. -/
theorem bigJFixed_node_spectral (Y F : SmoothProjectiveComplexVariety)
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
    let fixed (T : StackInGroupoids.{0}) {A B : DerivedCategory (DifferentialStackModules T)}
        (α : A ≅ A) (r : A ⟶ B) := ∃ P : Retract B A, P.r = r ∧ bigJFixed_spectral_retract (α.hom - 𝟙 A) P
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
    BigJFixedNodeImages F V χ
      ((DerivedCategory.homologyFunctor (DifferentialStackModules (schemeStack F.scheme)) 0).mapIso actIso)
      ∧ fixed (schemeStack F.scheme) actIso (RelativeDmCotangentDescent hX hF hS.isAlgebraicStack hS.isAlgebraicStack
          (schemeStackMap Y.structureMap) (schemeStackMap F.structureMap) g b cell AX AF).val := by
  intro fixed X Z₀ hX hF hS g b a u cell φX φF eu du K Z hZ p q w ep ea θ hd k
  refine Exists.elim (bigJFixed_node_linearized Y F i hWt V hV t ht χ hχ ht2 AX AF hM hN
    cell φX φF eu hZ p q w ep ea θ hd) fun β h₁ => ?_
  refine Exists.elim h₁ fun gamma hi => ?_
  refine Exists.elim (bigJFixed_translation_separation Y F i hWt V hV t ht AX AF hM hN
    cell φX φF eu hZ p q w ep ea θ hd) fun β' h₂ => ?_
  refine Exists.elim h₂ fun gamma' hs => ?_
  have hb : β' = β := Iso.ext (schemeStack_twoCell_eq _ _ _ _ _)
  have hg : gamma' = gamma := Iso.ext (schemeStack_twoCell_eq _ _ _ _ _)
  rw [hb,hg] at hs
  refine ⟨β,gamma,?_⟩
  intro actIso
  refine ⟨hi,?_⟩
  obtain ⟨l,hl,hr,he,hu⟩ := hs
  refine ⟨⟨l,_,hl⟩,rfl,?_⟩
  exact bigJFixed_node_invert actIso _ hr he hu
end HodgeAtoms.Stack
