module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_absolute_mixed_obstruction_descent
public import HodgeAtoms.Nodes.Concepts.is_presented_dm_pullback_iso
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.family_factor
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.prescribed
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.invariant_cotangent
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_relative_data
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.trivial_truncated.stage_square
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.scheme_stack_map_representable_flat

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] instCategoryDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- The absolute marking and the relative marked comparison on the principal cover give
the comparison with the stage arrow for every resolution of the relative source. -/
theorem mixedStageArrowOfMarkedComparison {r : ℕ}
    (X : AffineEquivariantDMStack ℂ r) {v : ℤ} {r₁ r₀ : ℕ} :
    let S := Spec (CommRingCat.of ℂ)
    let T := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
    let M := X.toStackOver
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hX := X.isDM.1
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T M hX
    let hGS := (groupSchemeActionProduct_isDeligneMumford T base (schemeStack_isDeligneMumford S)).isAlgebraicStack
    let q := stackActionQuotientForget T X.stack X.action
    let D := absoluteEdidinGrahamMixedSpaces q
    ∀ {act : DmStackGroupAction (G := T.X) M.X M.toBase}
      {actS : DmStackGroupAction (G := T.X) base.X base.toBase}
      {m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS}
      (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m hX hS hGX hGS (inferInstance : Flat T.X.hom))
      (A : EdidinGrahamCompatibleObstructionTheories D (X.comparisons v) 0 r₁ r₀)
      (a : EdidinGrahamStablePair (K := ℂ) r v M.chowDimension),
    let Z := a.mixed q
    let P := a.principalCover q
    let U := a.pair.torsorObject
    let z := (StackOver.twoFibreProductSnd q a.classifying).left
    let u : StackInGroupoids.Hom P.X (schemeStack U.E.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{1, 0} z (schemeStackMap U.π.left)
    let t := schemeStackMap U.E.hom
    let cover := (a.principalProjection q).left
    let hZ := ((X.comparisons v).mixedDM a).1
    let hU := (schemeStack_isDeligneMumford U.E.left).isAlgebraicStack
    let f := (A.diagram.stage a).left
    ∀ (p : StackInGroupoids.Hom P.X M.X)
      (e : (p ≫ M.toBase : P.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅ u ≫ t)
      (b : StackInGroupoids.Hom (schemeStack U.E.left) (a.mixed D.baseAction).X)
      (eb : Nonempty ((b ≫ (StackOver.twoFibreProductSnd D.baseAction a.classifying).left :
        (schemeStack U.E.left).toSchPseudofunctor ⟶ (schemeStack a.pair.quotient.left).toSchPseudofunctor) ≅
          schemeStackMap U.π.left))
      (cell : (cover ≫ f : P.X.toSchPseudofunctor ⟶ (a.mixed D.baseAction).X.toSchPseudofunctor) ≅ u ≫ b)
      (hP : IsDeligneMumford P.X)
      (afterAction : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (StackInGroupoids.twoFiberProduct cover cover).toSchPseudofunctor)
          (G := M.X.toSchPseudofunctor))
        ((TauCeti.Stack.twoFiberProduct.snd.{1, 0} cover cover).vcomp p)
        ((a.cechActionTransition q M p e).val.vcomp act.smul))
      (C : RelativeDmCotangentPresentation u)
      (sq : IsTwoCartesianWithCell M.toBase t p u e)
      (absMark :
      let O := a.markedActionOverlap q M act p e afterAction
      let Zcot := (RelativeDmCotangentDescent hZ hP (A.stageBase a).1 hU f u cover b cell
        (A.stage a).presentation C).val
      let Xcot := (RelativeDmCotangentDescent hX hP hS hU M.toBase u p t e E.underlying.presentation C).val
      IsIso Zcot ∧ IsIso Xcot ∧
      ∃ j : (dmStackDerivedPullback cover hZ hP).obj (DerivedCategory.Q.obj (A.stage a).resolution) ≅
          (dmStackDerivedPullback p hX hP).obj E.E,
        Sheaf.IsPresentedPullbackIso (inducedEtaleRingedToposMorphism cover hZ hP)
          (inducedEtaleRingedToposMorphism p hX hP) (A.stage a).resolution
          E.underlying.resolution j ∧
        DmEquivariantTorsorObjectMarking cover p act O hX hP hZ hGX
          E.linearization.hTriple j E.sourceDescent ∧
        (dmStackDerivedPullback cover hZ hP).map (A.stage a).morphism ≫ Zcot =
          j.hom ≫ (dmStackDerivedPullback p hX hP).map E.underlying.morphism ≫ Xcot),
    let O := a.markedActionOverlap q M act p e afterAction
    let hB := (schemeStack_isDeligneMumford a.pair.quotient.left).isAlgebraicStack
    let B := (StackOver.twoFibreProductSnd D.baseAction a.classifying).left
    let af := Bicategory.leftUnitor (B := SchPseudofunctor.{0}) z ≪≫
      eqToIso (C := St Z.X ⟶ St (schemeStack a.pair.quotient.left)) (hom_schemeStack_eq_of_iso (A.diagram.stageTorsor a))
    ∀ {D₁ D₂ R : StackInGroupoids.{0}}
      (h₁ : IsAlgebraicStack D₁) (h₂ : IsAlgebraicStack D₂) (hR : IsAlgebraicStack R)
      (l : StackInGroupoids.Hom M.X D₁) (b₁ : StackInGroupoids.Hom D₁ (schemeStack S))
      (h₀ : M.toBase = l.vcomp b₁)
      (g : StackInGroupoids.Hom Z.X D₂) (b₂ : StackInGroupoids.Hom D₂ (schemeStack a.pair.quotient.left))
      (hg : z = g.vcomp b₂)
      (w : StackInGroupoids.Hom P.X R) (d : StackInGroupoids.Hom R (schemeStack U.E.left))
      (i : StackInGroupoids.Hom R D₂) (j : StackInGroupoids.Hom R D₁)
      (ei : (i ≫ b₂ : St R ⟶ St (schemeStack a.pair.quotient.left)) ≅ d ≫ schemeStackMap U.π.left)
      (ej : (j ≫ b₁ : St R ⟶ St (schemeStack S)) ≅ d ≫ t)
      (eg : (cover ≫ g : St P.X ⟶ St D₂) ≅ w ≫ i) (el : (p ≫ l : St P.X ⟶ St D₁) ≅ w ≫ j) (aw : 𝟙 (St P.X) ≫ u ≅ w ≫ d)
      (pF : RelativeDmCotangentPresentation M.toBase) (marked : E.underlying.presentation = pF)
      (I₁ : RelativeDmCotangentPresentation l) (I₂ : RelativeDmCotangentPresentation g)
      (W : RelativeDmCotangentPresentation w)
      (et : (h₀ ▸ pF : RelativeDmCotangentPresentation (l.vcomp b₁)).cotangentObject hX hS = pF.cotangentObject hX hS)
      (trans : RelativeDmCotangentPresentationMap (X := M.X) (S := schemeStack S) (X' := M.X) (S' := D₁)
        (h₀ ▸ pF : RelativeDmCotangentPresentation (l.vcomp b₁)) I₁ (𝟙 (St M.X)) b₁
        (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (l.vcomp b₁))),
    let ag := Bicategory.leftUnitor (B := SchPseudofunctor.{0}) z ≪≫
      eqToIso (C := St Z.X ⟶ St (schemeStack a.pair.quotient.left)) hg
    let Zrel := (RelativeDmCotangentDescent hZ hP h₂ hR g w cover i eg I₂ W).val
    let Xrel := (RelativeDmCotangentDescent hX hP h₁ hR l w p j el I₁ W).val
    let J := dmStackDerivedPullback cover hZ hP
    let N := dmStackDerivedPullback p hX hP
    ∀ (hz : IsIso Zrel) (hx : IsIso Xrel)
      {V : Der[M.X]} {F : Der[Z.X]}
      (ht : IsDeligneMumford (tripDom (G := T.X) M.toBase))
      (dE : EquivariantActionGroupoidDescent S T.X hX act V hGX (smallEtaleHasDerivedCategory _)
        ht (smallEtaleHasDerivedCategory _))
      (φ' : V ⟶ I₁.cotangentObject hX h₁) (φ : F ⟶ I₂.cotangentObject hZ h₂)
      (hF : IsDmSmallQcoh hZ F) (hI : IsDmSmallQcoh hZ (I₂.cotangentObject hZ h₂))
      (jE : J.obj F ≅ N.obj V)
      (hmark : DmEquivariantTorsorObjectMarking cover p act O hX hP hZ hGX ht jE dE)
      (comm : J.map φ ≫ Zrel = jE.hom ≫ N.map φ' ≫ Xrel)
      (R₀ : CochainComplex (DifferentialStackModules Z.X) ℤ) (res : DerivedCategory.Q.obj R₀ ≅ F)
      (P₀ : RelativeDmCotangentPresentation z),
    let c := (RelativeDmCotangentDescent hZ hZ hB (A.stageBase a).1 z f (𝟙 _) B af P₀ (A.stage a).presentation).val
    let d₀ := (RelativeDmCotangentDescent hZ hZ hB h₂ z g (𝟙 _) b₂ ag P₀ I₂).val
    ∃ b₀ : (A.stage a).presentation.cotangentObject hZ (A.stageBase a).1 ⟶ I₂.cotangentObject hZ h₂,
      c ≫ b₀ = d₀ ∧ MixedArrowComparison q a act hX hGX ht E.sourceDescent dE
        (E.underlying.morphism ≫ eqToHom (congrArg (fun P : RelativeDmCotangentPresentation M.toBase =>
          P.cotangentObject hX hS) marked)) φ'
        (eqToHom et.symm ≫ relativeDmCotangentChangeBaseMap (f := l.vcomp b₁) (g := l)
          (A := (h₀ ▸ pF : RelativeDmCotangentPresentation (l.vcomp b₁))) (G := I₁) b₁
          (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (l.vcomp b₁)) trans hX h₁ hS)
        hZ (A.stage a).morphism (res.hom ≫ φ) b₀ := by
  intro S T M base hX hS hGX hGS q D act actS m E A a Z P U z u t cover hZ hU f p e b eb cell hP afterAction C sq absMark
  intro O hB B af D₁ D₂ R h₁ h₂ hR l b₁ h₀ g b₂ hg w d i j ei ej eg el aw pF marked
  subst pF
  intro I₁ I₂ W et trans ag Zrel Xrel J N hz hx V F ht dE φ' φ hF hI jE hmark comm R₀ res P₀ c d₀
  obtain ⟨ek⟩ := eb
  obtain ⟨hz₀, hx₀, jW, _, hw, hu⟩ := absMark
  have hp : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) p := by
    have := (goodPairTorsor_smoothSurjective a).2.2
    exact isRepresentableWith_fst_of_isTwoCartesian (isTwoCartesian_of_withCell sq)
      (schemeStackMap_representableFlat U.E.hom)
  let al := Bicategory.leftUnitor (B := SchPseudofunctor.{0}) M.toBase ≪≫
    eqToIso (C := St M.X ⟶ St (schemeStack S)) h₀
  obtain ⟨b₀, hb, test⟩ := mixedArrowComparisonOfCotangentFamily q a act hX hGX ht hZ p hp hP O
    hB hS hU (A.stageBase a).1 h₂ h₁ hR z u f B (absoluteMixedStageSnd_isFiberwiseEquiv q a)
    g b₂ l b₁ w d af ag al aw i j b (schemeStackMap U.π.left) t ei ej ek cell eg el
    (twoFibreProductComm z (schemeStackMap U.π.left)) e P₀ E.underlying.presentation C
    (A.stage a).presentation I₂ I₁ W hz₀ hx₀ hz hx E.sourceDescent dE E.underlying.morphism φ'
    (A.stage a).morphism φ hF hI jW jE hw hmark hu comm
  refine ⟨b₀, hb, ?_⟩
  rw [relativeDmCotangentChangeBaseMap_cast hX h₁ hS l b₁ I₁ M.toBase h₀ E.underlying.presentation et trans,
    eqToHom_refl, Category.comp_id]
  exact test res

end HodgeAtoms
