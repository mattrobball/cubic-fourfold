module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lift_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.etale_section
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.exact_right
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv_scheme
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
set_option quotPrecheck false
local notation "FLF(" X "," M ")" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))) M
local notation "L(" X ")" => DerivedCategory.singleFunctor (DifferentialStackModules X) 0
set_option backward.isDefEq.respectTransparency false

/-- Lift a splitting in the homology square of two smooth cotangent presentations and identify its homology. -/
theorem bigJFixed_liftDifferential {X F : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F) (i : StackInGroupoids.Hom F X)
    {M : DifferentialStackModules X} {N : DifferentialStackModules F}
    (hM : FLF(X,M)) (hN : FLF(F,N))
    {A : DerivedCategory (DifferentialStackModules X)} {B : DerivedCategory (DifferentialStackModules F)}
    (φX : (L(X)).obj M ≅ A) (φF : (L(F)).obj N ≅ B)
    (δ : (dmStackDerivedPullback i hX hF).obj A ⟶ B)
    {U V : DifferentialStackModules F} (d : U ⟶ V) :
    let H := DerivedCategory.homologyFunctor (DifferentialStackModules F) 0
    let P := dmStackDerivedPullback i hX hF
    ∀ (w : H.obj (P.obj A) ≅ U) (z : H.obj B ≅ V), H.map δ ≫ z.hom = w.hom ≫ d →
    V.IsFiniteType ∧ ∀ s : V ⟶ U, s ≫ d = 𝟙 _ →
      ∃ l : (L(F)).obj N ⟶ P.obj ((L(X)).obj M),
        l ≫ P.map φX.hom ≫ δ = φF.hom ∧
        H.map l ≫ H.map (P.map φX.hom) ≫ w.hom = H.map φF.hom ≫ z.hom ≫ s := by
  intro H P w z h
  let E := (DerivedCategory.singleFunctorCompHomologyFunctorIso (DifferentialStackModules F) 0).symm.app N ≪≫
    H.mapIso φF ≪≫ z
  have : N.IsFinitePresentation := hN.2
  refine ⟨SheafOfModules.IsFiniteType.of_iso (M := N) E, ?_⟩
  intro s hs
  obtain ⟨e⟩ := bigJFixed_pullSingle hX hF i M hM
  let p := P.map φX.hom ≫ δ ≫ φF.inv
  have hp : H.map p ≫ (H.mapIso φF ≪≫ z).hom = (H.mapIso (P.mapIso φX) ≪≫ w).hom ≫ d := by
    change H.map p ≫ H.map φF.hom ≫ z.hom = (H.map (P.map φX.hom) ≫ w.hom) ≫ d
    rw [← Category.assoc, ← H.map_comp, show p ≫ φF.hom = P.map φX.hom ≫ δ by
      unfold p; rw [Category.assoc, Category.assoc, φF.inv_hom_id, Category.comp_id],
      H.map_comp, Category.assoc, h, Category.assoc]
  obtain ⟨l,hl,hl'⟩ := bigJFixed_liftSection e p (H.mapIso (P.mapIso φX) ≪≫ w)
    (H.mapIso φF ≪≫ z) d s hp hs
  refine ⟨l, ?_, ?_⟩
  · have hh := congrArg (fun a => a ≫ φF.hom) hl
    dsimp only [p] at hh
    simpa only [Category.assoc, φF.inv_hom_id, Category.comp_id, Category.id_comp] using hh
  · rw [← Category.assoc (H.map φF.hom)]
    exact hl'

/-- Lift an invariant splitting of the ordinary differential along a closed immersion to cotangent descent. -/
theorem bigJFixed_sectionOfDifferential {B : Scheme.{0}} (X Z : StackOver B)
    (hX : IsDeligneMumford X.X) (hF : IsDeligneMumford Z.X)
    (g : StackInGroupoids.Hom Z.X X.X) (hg : Stack.IsClosedImmersion g)
    (u : StackInGroupoids.Hom X.X X.X)
    (AX : RelativeDmCotangentPresentation X.toBase) (AF : RelativeDmCotangentPresentation Z.toBase)
    {M : DifferentialStackModules X.X} {N : DifferentialStackModules Z.X}
    (hM : FLF(X.X,M)) (hN : FLF(Z.X,N)) :
    let hS := schemeStack_isDeligneMumford B
    let b := Pseudofunctor.StrongTrans.id (schemeStack B).toSchPseudofunctor
    let P := dmStackDerivedPullback g hX hF
    let H := DerivedCategory.homologyFunctor (DifferentialStackModules Z.X) 0
    let Ω := dmBaseDifferentials hX X.toBase
    let C := dmModulePullback g hX hF
    ∀ (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := Z.X.toSchPseudofunctor) (G := (schemeStack B).toSchPseudofunctor)) (g.vcomp X.toBase) (Z.toBase.vcomp b))
      (φX : (L(X.X)).obj M ≅ AX.cotangentObject hX hS.isAlgebraicStack)
      (φF : (L(Z.X)).obj N ≅ AF.cotangentObject hF hS.isAlgebraicStack),
    let δ := (RelativeDmCotangentDescent hX hF hS.isAlgebraicStack hS.isAlgebraicStack
      X.toBase Z.toBase g b cell AX AF).val
    let ε := DerivedCategory.singleFunctorCompHomologyFunctorIso (DifferentialStackModules Z.X) 0
    let W := H.map (P.map φX.hom) ≫ H.map (P.map (dmCotangentToDifferentials (X := X) hX AX) ≫
      dmDegreeZeroPullback g hX hF Ω) ≫ ε.hom.app _
    ((dmBaseDifferentials hF Z.toBase).IsFiniteType →
      ∀ d : C.obj Ω ⟶ dmBaseDifferentials hF Z.toBase, Epi d →
        DmRelativeDifferentialOnSections hS hX hS hF X.toBase Z.toBase g d →
      ∃ (D : (dmModulePullback u hX hX).obj Ω ≅ Ω) (ha : g = g.vcomp u)
        (s : dmBaseDifferentials hF Z.toBase ⟶ C.obj Ω),
        DmRelativeDifferentialOnSections hS hX hS hX X.toBase X.toBase u D.hom ∧ s ≫ d = 𝟙 _ ∧
        s ≫ (dmModulePullbackCongr hX hF ha).hom.app Ω ≫
          (dmModulePullbackComp g u hF hX hX).inv.app Ω ≫ C.map D.hom = s) →
    ∃ (l : (L(Z.X)).obj N ⟶ P.obj ((L(X.X)).obj M))
      (D : (dmModulePullback u hX hX).obj Ω ≅ Ω) (ha : g = g.vcomp u),
      l ≫ P.map φX.hom ≫ δ = φF.hom ∧
      DmRelativeDifferentialOnSections hS hX hS hX X.toBase X.toBase u D.hom ∧
      (H.map l ≫ W) ≫ (dmModulePullbackCongr hX hF ha).hom.app Ω ≫
        (dmModulePullbackComp g u hF hX hX).inv.app Ω ≫ C.map D.hom = H.map l ≫ W := by
  intro hS b P H Ω C cell φX φF δ ε W spl
  obtain ⟨d,w,z,hd,hw,_,hsq⟩ := dmCotangent_homologyZero_square X Z hX hF g b cell AX AF
  obtain ⟨hep,_⟩ := dmConormal_differential_exact_right X Z hX hF g
    hg cell hS d hd
  obtain ⟨hf,lift⟩ := bigJFixed_liftDifferential hX hF g hM hN φX φF δ d w z hsq
  obtain ⟨D,ha,s,hD,hs,hi⟩ := spl hf d hep hd
  obtain ⟨l,hl,h⟩ := lift s hs
  refine ⟨l,D,ha,hl,hD,?_⟩
  rw [hw] at h
  change H.map l ≫ W = _ at h
  rw [h, Category.assoc, Category.assoc, hi]



set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false
/-- The cotangent map of the fixed component has a derived section whose homology is invariant under the given torus point. -/
theorem bigJFixed_cotangentSection (Y F : SmoothProjectiveComplexVariety)
    [ModObj (T₀).X Y.over] (i : F.over ⟶ Y.over) [AlgebraicGeometry.IsClosedImmersion i.left]
    {Wt : Finset ℤ} (hWt : 0 ∉ Wt) (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (hV : IsNormalWeightDecomposition Y F i Wt V)
    (t : 𝟙_ (Over S) ⟶ (T₀).X)
    (ht : ∀ j : Wt, (ClosedPointAction.pointsEquiv t).val ^ (j : ℤ) ≠ 1)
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
    let H := DerivedCategory.homologyFunctor (DifferentialStackModules (schemeStack F.scheme)) 0
    let Ω := dmBaseDifferentials hX (schemeStackMap Y.structureMap)
    let C := dmModulePullback g hX hF
    ∀ (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := (schemeStack F.scheme).toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor)) (g.vcomp (schemeStackMap Y.structureMap)) ((schemeStackMap F.structureMap).vcomp b))
      (φX : (L((schemeStack Y.scheme))).obj M ≅ AX.cotangentObject hX hS.isAlgebraicStack)
      (φF : (L((schemeStack F.scheme))).obj N ≅ AF.cotangentObject hF hS.isAlgebraicStack),
    let δ := (RelativeDmCotangentDescent hX hF hS.isAlgebraicStack hS.isAlgebraicStack
      (schemeStackMap Y.structureMap) (schemeStackMap F.structureMap) g b cell AX AF).val
    let ε := DerivedCategory.singleFunctorCompHomologyFunctorIso (DifferentialStackModules (schemeStack F.scheme)) 0
    let W := H.map (P.map φX.hom) ≫ H.map (P.map (dmCotangentToDifferentials (X := X) hX AX) ≫
      dmDegreeZeroPullback g hX hF Ω) ≫ ε.hom.app _
    ∃ (l : (L((schemeStack F.scheme))).obj N ⟶ P.obj ((L((schemeStack Y.scheme))).obj M))
      (D : (dmModulePullback u hX hX).obj Ω ≅ Ω) (ha : g = g.vcomp u),
      l ≫ P.map φX.hom ≫ δ = φF.hom ∧
      DmRelativeDifferentialOnSections hS hX hS hX (schemeStackMap Y.structureMap) (schemeStackMap Y.structureMap) u D.hom ∧
      (H.map l ≫ W) ≫ (dmModulePullbackCongr hX hF ha).hom.app Ω ≫
        (dmModulePullbackComp g u hF hX hX).inv.app Ω ≫ C.map D.hom = H.map l ≫ W := by
  intro X Z hX hF hS g b a u P H Ω C cell φX φF δ ε W
  have hh := bigJFixed_sectionOfDifferential X Z hX hF g (schemeStackMap_isClosedImmersion i.left)
    u AX AF hM hN cell φX φF
  apply hh
  intro hf
  with_reducible exact bigJFixed_etaleSection Y F i hWt V hV t ht hf cell

end HodgeAtoms
