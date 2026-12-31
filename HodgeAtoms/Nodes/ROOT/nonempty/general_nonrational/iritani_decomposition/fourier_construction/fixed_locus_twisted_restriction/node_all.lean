module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.action_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_single
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_spectral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_derived
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.reynolds_data
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.monomial_pullback
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.scheme_stack_two_cell
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules MonoidalCategory CartesianMonoidalCategory
open scoped ZeroObject MonObj Bicategory Pseudofunctor.StrongTrans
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
/-- The fixed projection and the full moving spectrum of the pulled cotangent translation in the derived category. -/
theorem bigJFixed_node_all (Y F : SmoothProjectiveComplexVariety)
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
    let δ := (RelativeDmCotangentDescent hX hF hS.isAlgebraicStack hS.isAlgebraicStack
          (schemeStackMap Y.structureMap) (schemeStackMap F.structureMap) g b cell AX AF).val
    (∃ P : Retract (AF.cotangentObject hF hS.isAlgebraicStack) A,
      P.r = δ ∧ bigJFixed_spectral_retract (actIso.hom - x 0) P) ∧
    (∀ j : Wt, ∃ P : Retract ((L((schemeStack F.scheme))).obj
      ((normalChartEtaleModule F.scheme).obj (V j).dual.obj)) A,
      bigJFixed_spectral_retract (actIso.hom - x (idx χ j)) P) ∧
    ∀ v : wt, v ≠ 0 → v ∉ Set.range (fun j : Wt => idx χ j) → (∃ P : Retract 0 A, bigJFixed_spectral_retract (actIso.hom - x v) P) := by
  intro z hz X Z₀ hX hF hS g b a u cell φX φF eu du K Z hZ p q w ep ea θ hd k
  refine Exists.elim (bigJFixed_node_derived Y F i hWt V hV t ht χ hχ ht2 AX AF hM hN z hz
    cell φX φF eu hZ p q w ep ea θ hd) fun β h₁ => ?_
  refine Exists.elim h₁ fun gamma hi => ?_
  refine Exists.elim (bigJFixed_node_spectral Y F i hWt V hV t ht χ hχ ht2 AX AF hM hN
    cell φX φF eu hZ p q w ep ea θ hd) fun β' h₂ => ?_
  refine Exists.elim h₂ fun gamma' hs => ?_
  have hb : β' = β := Iso.ext (schemeStack_twoCell_eq _ _ _ _ _)
  have hg : gamma' = gamma := Iso.ext (schemeStack_twoCell_eq _ _ _ _ _)
  rw [hb,hg] at hs
  refine ⟨β,gamma,?_⟩
  intro actIso A x δ
  refine ⟨?_,hi.1,fun v hv hn => ?_⟩
  · have h0 : x 0 = 𝟙 A := by
      let f := (schemeStackMap F.structureMap).vcomp (schemeStackMap z.left)
      have h : dmMonomialEndo f (0 : Fin 1 → ℤ) = 𝟙 _ := by
        apply dmMonomialEndo_eq_one_of_pullback
        intro U j
        rw [splitTorusMonomial_zero,map_one]
      change derivedUnitAction (Z := schemeStack F.scheme) (dmMonomialEndo f (0 : Fin 1 → ℤ)) A = 𝟙 A
      rw [h,derivedUnitAction_id]
    rw [h0]
    exact hs.2
  · refine ⟨⟨0,0,Limits.IsZero.eq_of_src (Limits.isZero_zero _) _ _⟩,
      (bigJFixed_spectral_retract_iff ..).mpr ⟨by exact Limits.zero_comp,by exact Limits.comp_zero,?_⟩⟩
    change IsIso (actIso.hom - x v + (0 : A ⟶ 0) ≫ (0 : 0 ⟶ A))
    rw [Limits.zero_comp,add_zero]
    exact hi.2 v hv hn
end HodgeAtoms.Stack
