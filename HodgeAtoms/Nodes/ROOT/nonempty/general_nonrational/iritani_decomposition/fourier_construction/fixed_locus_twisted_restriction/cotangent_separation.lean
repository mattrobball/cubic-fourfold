module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.invariant_cotangent_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.etale_separation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lift_separation
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.restriction.presentation
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cochain_correction.linearize_subquotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.generating
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.exact_right
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv_scheme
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

attribute [local instance_reducible] schemeStack
attribute [local irreducible] instCategoryDerivedCategory
seal Sheaf.modulePullback inducedEtaleRingedToposMorphism in
set_option cleanup.letToHave false in
/-- The pullback of the target cotangent complex splits into the fixed
quotient and a summand on which the separating action minus identity is invertible. -/
theorem bigJFixed_cotangent_separation (Y F : SmoothProjectiveComplexVariety)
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
    let P := dmStackDerivedPullback g hX hF
    let H := DerivedCategory.homologyFunctor (DifferentialStackModules (schemeStack F.scheme)) 0
    let Ω := dmBaseDifferentials hX (schemeStackMap Y.structureMap)
    let C := dmModulePullback g hX hF
    ∀ (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := (schemeStack F.scheme).toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor)) (g.vcomp (schemeStackMap Y.structureMap)) ((schemeStackMap F.structureMap).vcomp b))
      (_φX : (L((schemeStack Y.scheme))).obj M ≅ AX.cotangentObject hX hS.isAlgebraicStack)
      (_φF : (L((schemeStack F.scheme))).obj N ≅ AF.cotangentObject hF hS.isAlgebraicStack),
    let δ := (RelativeDmCotangentDescent hX hF hS.isAlgebraicStack hS.isAlgebraicStack
      (schemeStackMap Y.structureMap) (schemeStackMap F.structureMap) g b cell AX AF).val
    let eps := DerivedCategory.singleFunctorCompHomologyFunctorIso (DifferentialStackModules (schemeStack F.scheme)) 0
    let W := H.map (P.map (dmCotangentToDifferentials (X := X) hX AX) ≫
      dmDegreeZeroPullback g hX hF Ω) ≫ eps.hom.app _
    ∀ (sigma : P.obj (AX.cotangentObject hX hS.isAlgebraicStack) ⟶ P.obj (AX.cotangentObject hX hS.isAlgebraicStack))
      (D : (dmModulePullback u hX hX).obj Ω ≅ Ω) (ha : g = g.vcomp u),
      DmRelativeDifferentialOnSections hS hX hS hX (schemeStackMap Y.structureMap) (schemeStackMap Y.structureMap) u D.hom →
      H.map sigma ≫ W = W ≫ (dmModulePullbackCongr hX hF ha).hom.app Ω ≫
        (dmModulePullbackComp g u hF hX hX).inv.app Ω ≫ C.map D.hom →
      sep (schemeStack F.scheme) δ sigma := by
  intro outcome X Z hX hF hS g b a u P H Ω C cell φX φF δ eps W sigma D ha hD hsigma
  refine Exists.elim (dmCotangent_homologyZero_square X Z hX hF g b cell AX AF) fun d r => ?_
  refine r.elim fun w r => r.elim fun z hz => ?_
  have hd := hz.1
  have hw := hz.2.1
  have hsq := hz.2.2.2
  have hep := (dmConormal_differential_exact_right X Z hX hF g
    (schemeStackMap_isClosedImmersion i.left) cell hS d hd).1
  refine Nonempty.elim (bigJFixed_pullSingle hX hF g M hM) fun e₀ => ?_
  let e := (P.mapIso φX).symm ≪≫ e₀
  let k := eps.symm.app (C.obj M) ≪≫ H.mapIso e.symm ≪≫ w
  have hCM : FLF((schemeStack F.scheme),C.obj M) :=
    dmModulePullback_isFiniteLocallyFree g hX hF M hM
  have hq := isQuasicoherent_of_iso hF (isQuasicoherent_of_isFiniteLocallyFree_dm _ hCM) k
  have : (C.obj M).IsFinitePresentation := hCM.2
  have ht' := SheafOfModules.IsFiniteType.of_iso (M := C.obj M) k
  have : N.IsFinitePresentation := hN.2
  have hf := SheafOfModules.IsFiniteType.of_iso (M := N) (eps.symm.app N ≪≫ H.mapIso φF ≪≫ z)
  have sep := bigJFixed_etale_separation Y F i hWt V hV t ht hf cell d hep hd D ha hD hq ht'
  refine Exists.elim sep fun s hs => ?_
  let φ := (dmModulePullbackCongr hX hF ha).hom.app Ω ≫
    (dmModulePullbackComp g u hF hX hX).inv.app Ω ≫ C.map D.hom
  have lift := fun (T : StackInGroupoids.{0}) =>
    @bigJFixed_lift_separation (DifferentialStackModules T) _ _ (smallEtaleHasDerivedCategory T)
  refine @lift (schemeStack F.scheme) _ _ _ _ _ _ e φF.symm δ sigma d s φ w z hsq ?_ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
  rw [hw]
  exact hsigma

end HodgeAtoms
