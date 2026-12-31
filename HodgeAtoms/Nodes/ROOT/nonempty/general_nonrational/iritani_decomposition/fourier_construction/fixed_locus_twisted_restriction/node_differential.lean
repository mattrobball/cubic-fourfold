module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_images
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_separation
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.restriction.presentation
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

/-- Compose the two differential comparisons after identifying the source
endomorphism and the middle comparison with their formulas. -/
theorem bigJFixed_node_intertwine {C : Type*} [Category* C] {U V W : C}
    (w : U ≅ V) (E : V ≅ W) {a b : U ⟶ U} {f : U ⟶ V} {d : V ⟶ V} {e : W ⟶ W}
    (ha : a = b) (hw : w.hom = f) (hs : b ≫ f = f ≫ d) (he : d ≫ E.hom = E.hom ≫ e) :
    a ≫ (w ≪≫ E).hom = (w ≪≫ E).hom ≫ e := by
  subst a f
  rw [Iso.trans_hom, ← Category.assoc, hs, Category.assoc, he, Category.assoc]
attribute [local instance_reducible] schemeStack
attribute [local irreducible] instCategoryDerivedCategory
seal Sheaf.modulePullback inducedEtaleRingedToposMorphism in
set_option cleanup.letToHave false in
/-- Compare the forward differential in degree zero with the scheme translation. -/
theorem bigJFixed_node_differential (Y F : SmoothProjectiveComplexVariety)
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
    let X : StackOver S := ⟨schemeStack Y.scheme, schemeStackMap Y.structureMap⟩
    let _Z : StackOver S := ⟨schemeStack F.scheme, schemeStackMap F.structureMap⟩
    let hX := schemeStack_isDeligneMumford Y.scheme
    let hF := schemeStack_isDeligneMumford F.scheme
    let hS := schemeStack_isDeligneMumford S
    let g := schemeStackMap i.left
    let b := Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor
    let a := (SemiCartesianMonoidalCategory.toUnit Y.over ≫ t) • (𝟙 Y.over)
    let u := schemeStackMap a.left
    let P := dmStackDerivedPullback g hX hF
    ∀ (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := (schemeStack F.scheme).toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor)) (g.vcomp (schemeStackMap Y.structureMap)) ((schemeStackMap F.structureMap).vcomp b))
      (_φX : (L((schemeStack Y.scheme))).obj M ≅ AX.cotangentObject hX hS.isAlgebraicStack)
      (_φF : (L((schemeStack F.scheme))).obj N ≅ AF.cotangentObject hF hS.isAlgebraicStack),
    ∀ (ha : g = g.vcomp u)
      (eu : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := X.X.toSchPseudofunctor)
        (G := (schemeStack S).toSchPseudofunctor)) (u.vcomp X.toBase) (X.toBase.vcomp b)),
    let du := (RelativeDmCotangentDescent hX hX hS.isAlgebraicStack hS.isAlgebraicStack
      X.toBase X.toBase u b eu AX AX).val
    let c := @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack F.scheme).toSchPseudofunctor) (G := X.X.toSchPseudofunctor)) _ _ ha
    let σ := (dmEtaleDerivedTwoMorphism hX hF c ≪≫ dmDerivedPullbackCompIso u g hX hX hF).hom.app
      (AX.cotangentObject hX hS.isAlgebraicStack) ≫ P.map du
    let H := DerivedCategory.homologyFunctor (DifferentialStackModules (schemeStack F.scheme)) 0
    let U := H.obj (P.obj (AX.cotangentObject hX hS.isAlgebraicStack))
    ∀ (α : U ≅ U) (_ : α.inv = H.map σ),
    BigJFixedNodeImages F V χ α := by
  intro X Z hX hF hS g b a u P cell φX φF ha eu du c σ H U α hα
  refine (bigJFixed_node_images_iff F V χ α).2 ?_
  intro R hp hoP hdP he
  obtain ⟨_,D,_,_,hd,_⟩ := bigJFixed_cotangentSection Y F i hWt V hV t ht AX AF hM hN cell φX φF
  have hiso : IsIso a.left := (bigJFixed_fixedTranslation Y F i hWt V hV t).1
  have ca : i.left ≫ a.left = 𝟙 _ ≫ i.left := (bigJFixed_fixedTranslation Y F i hWt V hV t).2
  refine bigJFixed_node_scheme Y F i hWt V hV t χ hχ ht2 α R hp hoP hdP he ?_
  refine Exists.elim (bigJFixed_scheme_endomorphism Y F i.left a.left a.w ca ha D hd) fun E hE => ?_
  refine Exists.elim (dmCotangent_homologyZero_square X Z hX hF g b cell AX AF) fun d r => ?_
  refine r.elim fun w r => r.elim fun z hz => ?_
  refine ⟨ca, w ≪≫ E, ?_⟩
  have hw := hz.2.1
  have hs := bigJFixed_cotangent_action X hX hF g u AX ha eu D hd
  exact bigJFixed_node_intertwine w E hα hw hs hE
end HodgeAtoms.Stack
