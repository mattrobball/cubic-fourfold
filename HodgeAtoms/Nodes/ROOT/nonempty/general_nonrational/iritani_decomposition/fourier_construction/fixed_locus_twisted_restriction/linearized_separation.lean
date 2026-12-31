module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.translation_separation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.translated_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.inverse_translation
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules MonoidalCategory CartesianMonoidalCategory Opposite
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
/-- The actual target cotangent linearization at a separating point gives
a section over the target and a fixed splitting over the fixed locus. -/
theorem bigJFixed_linearized_separation (Y F : SmoothProjectiveComplexVariety)
    [ModObj (T₀).X Y.over] (i : F.over ⟶ Y.over) [AlgebraicGeometry.IsClosedImmersion i.left]
    {Wt : Finset ℤ} (hWt : 0 ∉ Wt) (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (hV : IsNormalWeightDecomposition Y F i Wt V)
    (G : Grp (Over S)) (ρ : G ⟶ T₀) (t : 𝟙_ (Over S) ⟶ G.X)
    (ht : ∀ j : Wt, (ClosedPointAction.pointsEquiv (t ≫ ρ.hom.hom)).val ^ (j : ℤ) ≠ 1)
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
    ∀ (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := (schemeStack F.scheme).toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor)) (g.vcomp (schemeStackMap Y.structureMap)) ((schemeStackMap F.structureMap).vcomp b))
      (_φX : (L((schemeStack Y.scheme))).obj M ≅ AX.cotangentObject hX hS.isAlgebraicStack)
      (_φF : (L((schemeStack F.scheme))).obj N ≅ AF.cotangentObject hF hS.isAlgebraicStack),
    let δ := (RelativeDmCotangentDescent hX hF hS.isAlgebraicStack hS.isAlgebraicStack
      (schemeStackMap Y.structureMap) (schemeStackMap F.structureMap) g b cell AX AF).val
    let B : StackOver S := ⟨schemeStack S,b⟩
    let K := AX.cotangentObject hX hS.isAlgebraicStack
    let Z := (groupSchemeActionProduct G.X X).X
    let p := groupSchemeActionProjectionPseudofunctor G.X X
    letI : ModObj G.X Y.over := Mod.scalarRestriction ρ.hom.hom Y.over
    ∀ (act : DmStackGroupAction («S» := S) (G := G.X) X.X X.toBase)
      (_ : ∀ (A : Scheme.{0}) (z : Z.toSchPseudofunctor.obj ⟨op A⟩)
        {k : A ⟶ S} (r : Over.mk k ⟶ G.X) (y : Over.mk k ⟶ Y.over),
        z.fst.down.as = r.left → z.snd.down.as = y.left →
        ((act.smul.app ⟨op A⟩).toFunctor.obj z).down.as = (r • y).left)
      {b₀ : DmStackGroupAction («S» := S) (G := G.X) B.X B.toBase}
      (m : EquivariantDmStackMorphism X.X B.X X.toBase B.toBase X.toBase act b₀)
      (hZ : IsDeligneMumford Z) (hT : IsAlgebraicStack (groupSchemeActionProduct G.X B).X)
      (R : RelativeDmCotangentPresentation m.onProduct) (hf : AlgebraicGeometry.Flat G.X.hom),
    let θ := dmCotangentTorusLinearization (X := X) (Y := B) m hX hS.isAlgebraicStack hZ hT AX R hf
    ∃ (w : StackInGroupoids.Hom X.X Z)
      (_ep : Cell(X.X,X.X; w.vcomp p, 𝟙 X.X.toSchPseudofunctor)),
      w.vcomp (actFst (G := G.X) X.toBase) = X.toBase.vcomp (schemeStackMap t.left) ∧
    let k : StackInGroupoids.Hom (schemeStack F.scheme) Z := g.vcomp w
    ∃ (β : Cell(schemeStack F.scheme,schemeStack Y.scheme;k.vcomp p,g))
      (ea : Cell(schemeStack F.scheme,schemeStack Y.scheme;k.vcomp act.smul,g)),
    let actIso := (dmEtaleDerivedTriangleComparison (X := Z) («S» := (schemeStack Y.scheme)) (T := (schemeStack F.scheme)) p k g β hZ hX hF).symm.app K ≪≫
      (dmStackDerivedPullback (X := Z) (X' := schemeStack F.scheme) k hZ hF).mapIso θ ≪≫
      (dmEtaleDerivedTriangleComparison (X := Z) («S» := (schemeStack Y.scheme)) (T := (schemeStack F.scheme)) act.smul k g ea hZ hX hF).app K
    sep (schemeStack F.scheme) δ actIso.inv := by
  intro sep X Z₀ hX hF hS g b cell φX φF δ B K Z p act hact b₀ m hZ hT R hf θ
  obtain ⟨w,v,hw,⟨ep⟩,⟨d⟩,⟨bp⟩,⟨ba⟩,⟨ea⟩,⟨eu⟩⟩ :=
    bigJFixed_translated_cell T₀ G ρ Y.over t act hact b₀ m
  refine ⟨w,ep,hw,?_⟩
  exact bigJFixed_translation_separation Y F i hWt V hV (t ≫ ρ.hom.hom) ht AX AF hM hN
    cell φX φF eu hZ p act.smul w ep ea θ
    (bigJFixed_inverse_translation (X := X) hX m hS.isAlgebraicStack hZ hT AX R hf w v _
      d ep ea bp ba eu)
end HodgeAtoms
