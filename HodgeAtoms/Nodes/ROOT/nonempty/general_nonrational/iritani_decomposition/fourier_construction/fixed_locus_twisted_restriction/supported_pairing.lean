module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.basis_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.laurent_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.support_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_contract
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torus_fixed_component.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lifted_torus_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_trace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_closed
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.constant_avoid.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_motion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_fixed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.image_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.image_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coarse_factor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_trace
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076»
public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory TensorProduct Classical

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ



local notation "Λ" => Polynomial ℂ

open MonoidalCategory CartesianMonoidalCategory QRR
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

theorem bigJFixed_selected_trace :
    ∀ (Y : SmoothProjectiveComplexVariety) [actY : ModObj (T₀).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T).X Y.over := liftedTorusModObj Y.over
      ∀ (F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over) [IsClosedImmersion i.left],
        IsTorusFixedComponent Y F i →
      ∀ {Wt : Finset ℤ} (hw : 0 ∉ Wt) (V : Wt → FiniteLocallyFreeSheaf F.scheme),
        IsNormalWeightDecomposition Y F i Wt V →
        letI : MulAction ℂˣ (ComplexPoint F.over) :=
          Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
        letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
          trivialTorusAction_continuousSMul (ComplexPoint F.over)
    let n := 3
    let β : IntegralSingularHomology 2 (ComplexPoint Y.over) := 0
    let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    ∀ b : {b : T ⟶ T // TauCeti.GroupScheme.IsIsogeny b},
    letI : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    let M := X.toStackOver
    let act := (torusStableMapPostcompositionAction Y T hT n β).descendedAction
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T M X.isDM.1
    let hGS := (groupSchemeActionProduct_isDeligneMumford T base (schemeStack_isDeligneMumford S)).isAlgebraicStack
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ R : ReparametrizedHomotopyFixedData X.stack X.action,
    let s := TorusReparametrizations.ofIsogeny (𝟙 T) hT (TauCeti.GroupScheme.isIsogeny_id T)
    (∀ U : (Over S)ᵒᵖ, (((stackUnderlying (Scheme.fppfTopology.over S)).map
      (R.colimit.cocone.leg s)).app ⟨U⟩).toFunctor.IsEquivalence) →
    ∀ (actS : DmStackGroupAction (G := (T).X) base.X base.toBase)
      (_ : actS.smul = groupSchemeActionProjectionPseudofunctor (T).X base)
      (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
      (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m X.isDM.1 hS hGX hGS
        (inferInstance : Flat (T).X.hom))
      (r₁ r₀ : ℕ), IsNaturalStableMapObstructionTheory Y T hT (𝟙 T) n β E →
      E.underlying.HasRanks r₁ r₀ →
      let v := (r₀ : ℤ) - r₁
      v = gwVirtualDimension Y n β →
      let C := ConnectedComponents (StackPoints R.stackOver.X)
      ∀ (c : C) (I : FixedComponentLocalizationInclusion X R.toOriginalOver c),
      let Fc := trivialEquivariantDMStack I.stack I.isDM 1
      ∀ (x : LocalizedEquivariantChow Fc)
        (L : Fin n → StackFiniteLocallyFreeModule (stackActionQuotient T X.stack X.action).X)
        (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
        (χ : ULift.{0} (Fin 1) →₀ ℤ),
        (CoherentFixedComponentContribution 1 I.stack I.isDM X.stack rfl X.isDM.1 hS
          X.action (degreeStableMapStrictSliceAction Y T hT n β) act hGX I.equivariant
          E.underlying.presentation E.underlying.morphism E.sourceDescent.descentIso Fc x) →
        (∀ i, IsStableMapQuotientMarkedLine Y T hT n β (𝟙 T) i (L i)) →
        (b.val ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (ULift.up (0 : Fin 1)) (1 : ℤ))) =
          TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) χ →
        coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1))
          (equivariantChowCharacterGenerator (r := 1) χ)) = LaurentPolynomial.T 1 →
        (Stack.IsClosedImmersion (I.component.left.vcomp
          (R.toOriginalOver.left.vcomp (stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) 0).left))) →
        (∃ w : Fc.toStackOver.X.toSchPseudofunctor.obj ⟨op F.over.left⟩,
          HEq (((I.component.left.vcomp (R.toOriginalOver.left.vcomp
            (stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) 0).left)).app ⟨op F.over.left⟩).toFunctor.obj w)
            (ULift.up (Discrete.mk i.left) : ULift.{1} (Discrete (F.over.left ⟶ Y.scheme)))) →
        let G := Fc.toStackOver
        ∀ (proper : dmFiniteTypeProperStacks.IsProperStack G)
          (U : Over (AlgSpace.ofScheme.obj S)) (π : StackOver.Hom G (StackOver.ofAlgSpace U))
          (hc : coarseModuliSpaceDMStack G I.isDM.1 I.isDM.2.1 I.isDM.2.2 U.left π.left),
        let A := complexAlgebraicSpaceRealization.obj U
        letI : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
        letI : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
        let p := (complexAlgebraicSpaceSchemeMap Y.over (𝟙 _)).hom
        let cmp := IsHomeomorph.homeomorph p (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y.over)
        let ev := fun i : Fin n =>
          let mark := @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
            R.toOriginalOver (stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) i)
          let f := (coarseModuliFactorOver I.isDM π hc
            (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ I.component mark)).val
          cmp.symm.toContinuousMap.comp (complexAlgebraicSpaceRealization.map f).hom
        ∃ (r : ContinuousMap A (ComplexPoint F.over))
          (hr : ∀ (t : ℂˣ) (v : A), r (t • v) = t • r v),
          ev 0 = (Point.continuousMap i).comp r ∧
          ∀ y : CohomologyRing F,
            bigJFixed_componentScalar A
              (localizedTrivialActionBettiCycleClass 1 I.stack I.isDM proper π hc coeff x)
              ((borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
                (borelCohomologyRingPullback (R := ℂ) r hr
                  (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) (fun _ _ => rfl)
                    (Polynomial.C y)))) =
            eulerNormalizationTwistedCorrelator F hw V 3 0 ![y,1,1] 0 := by
  intro Y actY
  let : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T).X Y.over := liftedTorusModObj Y.over
  intro F i hi hf Wt hw V hV
  let : MulAction ℂˣ (ComplexPoint F.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  let : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint F.over)
  intro n β hT b
  let : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
  intro X M act base hS hGX hGS
  let _ := (torusReparametrizations_isFiltered hT).1
  intro R s hR actS ha m E r₁ r₀ hE hrank v hv C c I Fc x L coeff χ hx hL hb hχ hclosed hwit
  obtain ⟨w,hw'⟩ := hwit
  let G := Fc.toStackOver
  let mark := @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
    R.toOriginalOver (stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) 0)
  let f := @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ I.component mark
  have : ConnectedSpace (StackPoints G.X) := fixedComponent_connectedSpace I.component.left c I.isComponent
  have : IsLocallyNoetherian Y.scheme := LocallyOfFiniteType.isLocallyNoetherian Y.over.hom
  have he : ((f.left.app ⟨op F.scheme⟩).toFunctor.obj w).down.as = i.left :=
    congrArg (fun x : ULift.{1} (Discrete (F.scheme ⟶ Y.scheme)) => x.down.as) (eq_of_heq hw')
  have him := bigJFixed_image_iso (G := G.X) (Y := Y.scheme) f.left hclosed i.left w he (by
    intro Z j hj k hk hkj hv
    obtain ⟨v,hv⟩ := hv
    obtain ⟨t,ca,cb,hd⟩ := bigJFixed_normal_motion Y F i hw V hV
    let a := ((SemiCartesianMonoidalCategory.toUnit Y.over ≫ t) • (𝟙 Y.over)).left
    have hfix : j ≫ a = j := by
      rw [← hv]
      exact bigJFixed_family_fixed Y hT b R I Z v t
    exact bigJFixed_conormal_vanish (hkj.trans (Category.id_comp _).symm) ca cb
      (hfix.trans (Category.comp_id _).symm) hd)
  intro G' proper U π hc A p cmp ev
  let : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
  let : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
  obtain ⟨r,hr⟩ := bigJFixed_coarse_factor I.isDM π hc i f (fun v => (him S _).mp ⟨v,rfl⟩)
  have hrr : ∀ (t : ℂˣ) (v : A), r (t • v) = t • r v := fun _ _ => rfl
  refine ⟨r,hrr,hr,?_⟩
  obtain ⟨e,he,hq⟩ := bigJFixed_image_cap Y F i hf hw V hV b R hR actS ha m E r₁ r₀
    hE hrank hv c I x L coeff χ hx hL hb hχ hclosed him proper U π hc r hrr hr
  exact bigJFixed_cap_trace F hw V (fun _ _ => rfl) A (fun _ _ => rfl) r hrr
    (localizedTrivialActionBettiCycleClass 1 I.stack I.isDM proper π hc coeff x) e he hq

theorem bigJFixed_constant_fiber :
    ∀ (Y : SmoothProjectiveComplexVariety) [actY : ModObj (T₀).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T).X Y.over := liftedTorusModObj Y.over
      ∀ (F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over) [IsClosedImmersion i.left],
        IsTorusFixedComponent Y F i →
      ∀ {Wt : Finset ℤ} (hw : 0 ∉ Wt) (V : Wt → FiniteLocallyFreeSheaf F.scheme),
        IsNormalWeightDecomposition Y F i Wt V →
        letI : MulAction ℂˣ (ComplexPoint F.over) :=
          Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
        letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
          trivialTorusAction_continuousSMul (ComplexPoint F.over)
    let n := 3
    let β : IntegralSingularHomology 2 (ComplexPoint Y.over) := 0
    let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    ∀ b : {b : T ⟶ T // TauCeti.GroupScheme.IsIsogeny b},
    letI : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    let M := X.toStackOver
    let act := (torusStableMapPostcompositionAction Y T hT n β).descendedAction
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T M X.isDM.1
    let hGS := (groupSchemeActionProduct_isDeligneMumford T base (schemeStack_isDeligneMumford S)).isAlgebraicStack
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ R : ReparametrizedHomotopyFixedData X.stack X.action,
    let s := TorusReparametrizations.ofIsogeny (𝟙 T) hT (TauCeti.GroupScheme.isIsogeny_id T)
    (∀ U : (Over S)ᵒᵖ, (((stackUnderlying (Scheme.fppfTopology.over S)).map
      (R.colimit.cocone.leg s)).app ⟨U⟩).toFunctor.IsEquivalence) →
    ∀ (actS : DmStackGroupAction (G := (T).X) base.X base.toBase)
      (_ : actS.smul = groupSchemeActionProjectionPseudofunctor (T).X base)
      (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
      (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m X.isDM.1 hS hGX hGS
        (inferInstance : Flat (T).X.hom))
      (r₁ r₀ : ℕ), IsNaturalStableMapObstructionTheory Y T hT (𝟙 T) n β E →
      E.underlying.HasRanks r₁ r₀ →
      let v := (r₀ : ℤ) - r₁
      v = gwVirtualDimension Y n β →
      let C := ConnectedComponents (StackPoints R.stackOver.X)
      ∀ (I : ∀ c, FixedComponentLocalizationInclusion X R.toOriginalOver c),
      let Fc := fun c => trivialEquivariantDMStack (I c).stack (I c).isDM 1
      ∀ (x : ∀ c, LocalizedEquivariantChow (Fc c))
        (L : Fin n → StackFiniteLocallyFreeModule (stackActionQuotient T X.stack X.action).X)
        (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
        (χ : ULift.{0} (Fin 1) →₀ ℤ),
        (∀ c, CoherentFixedComponentContribution 1 (I c).stack (I c).isDM X.stack rfl X.isDM.1 hS
          X.action (degreeStableMapStrictSliceAction Y T hT n β) act hGX (I c).equivariant
          E.underlying.presentation E.underlying.morphism E.sourceDescent.descentIso (Fc c) (x c)) →
        (∀ i, IsStableMapQuotientMarkedLine Y T hT n β (𝟙 T) i (L i)) →
        (b.val ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (ULift.up (0 : Fin 1)) (1 : ℤ))) =
          TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) χ →
        coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1))
          (equivariantChowCharacterGenerator (r := 1) χ)) = LaurentPolynomial.T 1 →
        (∀ c, Stack.IsClosedImmersion ((I c).component.left.vcomp
          (R.toOriginalOver.left.vcomp (stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) 0).left))) →
        ∃ d : C, ∀ c : C,
        let G := (Fc c).toStackOver
        ∀ (proper : dmFiniteTypeProperStacks.IsProperStack G)
          (U : Over (AlgSpace.ofScheme.obj S)) (π : StackOver.Hom G (StackOver.ofAlgSpace U))
          (hc : coarseModuliSpaceDMStack G (I c).isDM.1 (I c).isDM.2.1 (I c).isDM.2.2 U.left π.left),
        let A := complexAlgebraicSpaceRealization.obj U
        letI : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
        letI : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
        let p := (complexAlgebraicSpaceSchemeMap Y.over (𝟙 _)).hom
        let cmp := IsHomeomorph.homeomorph p (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y.over)
        let ev := fun i : Fin n =>
          let mark := @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
            R.toOriginalOver (stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) i)
          let f := (coarseModuliFactorOver (I c).isDM π hc
            (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ (I c).component mark)).val
          cmp.symm.toContinuousMap.comp (complexAlgebraicSpaceRealization.map f).hom
        (c ≠ d → ∀ u q, Point.map i q ≠ ev 0 u) ∧
        (c = d → ∃ (r : ContinuousMap A (ComplexPoint F.over))
          (hr : ∀ (t : ℂˣ) (v : A), r (t • v) = t • r v),
          ev 0 = (Point.continuousMap i).comp r ∧
          ∀ y : CohomologyRing F,
            bigJFixed_componentScalar A
              (localizedTrivialActionBettiCycleClass 1 (I c).stack (I c).isDM proper π hc coeff (x c))
              ((borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
                (borelCohomologyRingPullback (R := ℂ) r hr
                  (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) (fun _ _ => rfl)
                    (Polynomial.C y)))) =
            eulerNormalizationTwistedCorrelator F hw V 3 0 ![y,1,1] 0) := by
  intro Y actY
  let : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T).X Y.over := liftedTorusModObj Y.over
  intro F i hi hf Wt hw V hV
  let : MulAction ℂˣ (ComplexPoint F.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  let : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint F.over)
  intro n β hT b
  let : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
  intro X M act base hS hGX hGS
  let _ := (torusReparametrizations_isFiltered hT).1
  intro R s hR actS ha m E r₁ r₀ hE hr v hv C I Fc x L coeff χ hx hL hb hχ hclosed
  obtain ⟨d,w,hw'⟩ := bigJFixed_constant_component Y F i hf b.val hT R I
  refine ⟨d,?_⟩
  intro c G proper U π hc A p cmp ev
  refine ⟨fun hne => bigJFixed_constant_avoid Y F i hT R I d w hw' c hne U π hc,?_⟩
  intro he
  subst c
  exact bigJFixed_selected_trace Y F i hf hw V hV b R hR actS ha m E r₁ r₀
    hE hr hv d (I d) (x d) L coeff χ (hx d) hL hb hχ (hclosed d) ⟨w,hw'⟩ proper U π hc

theorem bigJFixed_constant_virtual :
    ∀ (Y : SmoothProjectiveComplexVariety) [actY : ModObj (T₀).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T).X Y.over := liftedTorusModObj Y.over
      ∀ (F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over) [IsClosedImmersion i.left],
        IsTorusFixedComponent Y F i →
      ∀ {Wt : Finset ℤ} (hw : 0 ∉ Wt) (V : Wt → FiniteLocallyFreeSheaf F.scheme),
        IsNormalWeightDecomposition Y F i Wt V →
        letI : MulAction ℂˣ (ComplexPoint F.over) :=
          Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
        letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
          trivialTorusAction_continuousSMul (ComplexPoint F.over)
        ∀ (heq : ∀ (t : ℂˣ) (q : ComplexPoint F.over),
            Point.continuousMap i (t • q) = t • Point.continuousMap i q),
        let B := BorelCohomologyRing (ComplexPoint Y.over) ℂ
        let res := fun x : B => (borelTrivialActionPolynomialEquiv (ComplexPoint F.over)
          (fun _ _ => rfl)).symm (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap i) heq x)
        let supported := fun x : B =>
          ∀ (A : Type) [TopologicalSpace A] [MulAction ℂˣ A] [ContinuousSMul ℂˣ A]
            (g : C(A,ComplexPoint Y.over)) (hg : ∀ (t : ℂˣ) (v : A), g (t • v) = t • g v)
            (_hz : ∀ v, g v ∈ MulAction.fixedPoints ℂˣ (ComplexPoint Y.over)),
            (∀ v q, Point.map i q ≠ g v) → borelCohomologyRingPullback (R := ℂ) g hg x = 0
    let n := 3
    let β : IntegralSingularHomology 2 (ComplexPoint Y.over) := 0
    let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    ∀ b : {b : T ⟶ T // TauCeti.GroupScheme.IsIsogeny b},
    letI : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    let M := X.toStackOver
    let act := (torusStableMapPostcompositionAction Y T hT n β).descendedAction
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T M X.isDM.1
    let hGS := (groupSchemeActionProduct_isDeligneMumford T base (schemeStack_isDeligneMumford S)).isAlgebraicStack
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ R : ReparametrizedHomotopyFixedData X.stack X.action,
    let s := TorusReparametrizations.ofIsogeny (𝟙 T) hT (TauCeti.GroupScheme.isIsogeny_id T)
    (∀ U : (Over S)ᵒᵖ, (((stackUnderlying (Scheme.fppfTopology.over S)).map
      (R.colimit.cocone.leg s)).app ⟨U⟩).toFunctor.IsEquivalence) →
    ∀ (actS : DmStackGroupAction (G := (T).X) base.X base.toBase)
      (_ : actS.smul = groupSchemeActionProjectionPseudofunctor (T).X base)
      (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
      (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m X.isDM.1 hS hGX hGS
        (inferInstance : Flat (T).X.hom))
      (r₁ r₀ : ℕ), IsNaturalStableMapObstructionTheory Y T hT (𝟙 T) n β E →
      E.underlying.HasRanks r₁ r₀ →
      let v := (r₀ : ℤ) - r₁
      v = gwVirtualDimension Y n β →
      let C := ConnectedComponents (StackPoints R.stackOver.X)
      ∀ (_ : Fintype C) (I : ∀ c, FixedComponentLocalizationInclusion X R.toOriginalOver c),
      let Fc := fun c => trivialEquivariantDMStack (I c).stack (I c).isDM 1
      ∀ (x : ∀ c, LocalizedEquivariantChow (Fc c))
        (L : Fin n → StackFiniteLocallyFreeModule (stackActionQuotient T X.stack X.action).X)
        (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
        (χ : ULift.{0} (Fin 1) →₀ ℤ),
        (∀ c, CoherentFixedComponentContribution 1 (I c).stack (I c).isDM X.stack rfl X.isDM.1 hS
          X.action (degreeStableMapStrictSliceAction Y T hT n β) act hGX (I c).equivariant
          E.underlying.presentation E.underlying.morphism E.sourceDescent.descentIso (Fc c) (x c)) →
        (∀ i, IsStableMapQuotientMarkedLine Y T hT n β (𝟙 T) i (L i)) →
        (b.val ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (ULift.up (0 : Fin 1)) (1 : ℤ))) =
          TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) χ →
        coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1))
          (equivariantChowCharacterGenerator (r := 1) χ)) = LaurentPolynomial.T 1 →
        ∀ P : C → B →+ Laur,
        (∀ c : C,
        let G := (Fc c).toStackOver
        ∃ (proper : dmFiniteTypeProperStacks.IsProperStack G)
          (U : Over (AlgSpace.ofScheme.obj S)) (π : StackOver.Hom G (StackOver.ofAlgSpace U))
          (hc : coarseModuliSpaceDMStack G (I c).isDM.1 (I c).isDM.2.1 (I c).isDM.2.2 U.left π.left),
        let A := complexAlgebraicSpaceRealization.obj U
        letI : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
        letI : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
        let p := (complexAlgebraicSpaceSchemeMap Y.over (𝟙 _)).hom
        let cmp := IsHomeomorph.homeomorph p (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y.over)
        let ev := fun i : Fin n =>
          let mark := @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
            R.toOriginalOver (stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) i)
          let f := (coarseModuliFactorOver (I c).isDM π hc
            (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ (I c).component mark)).val
          cmp.symm.toContinuousMap.comp (complexAlgebraicSpaceRealization.map f).hom
        ∃ he : ∀ i (t : ℂˣ) (u : A), ev i (t • u) = t • ev i u,
        ∀ w, P c w =
          bigJFixed_componentScalar A
            (localizedTrivialActionBettiCycleClass 1 (I c).stack (I c).isDM proper π hc coeff (x c))
            ((borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
              (borelCohomologyRingPullback (R := ℂ) (ev 0) (he 0) w))) →
        ∀ w : B, supported w →
        (∑ c, P c w) = ∑ j ∈ (res w).support, LaurentPolynomial.T (j : ℤ) *
          eulerNormalizationTwistedCorrelator F hw V 3 0 ![(res w).coeff j,1,1] 0 := by
  intro Y actY
  let : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T).X Y.over := liftedTorusModObj Y.over
  intro F i hi hf Wt hw V hV
  let : MulAction ℂˣ (ComplexPoint F.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  let : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint F.over)
  intro heq B res supported n β hT b
  let : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
  intro X M act base hS hGX hGS
  let _ := (torusReparametrizations_isFiltered hT).1
  intro R s hR actS ha m E r₁ r₀ hE hr v hv C fin I Fc x L coeff χ hx hL hb hχ P hp w hw'
  obtain ⟨d,hd⟩ := bigJFixed_constant_fiber Y F i hf hw V hV b R hR actS ha m E r₁ r₀
    hE hr hv I x L coeff χ hx hL hb hχ
    (fun c => bigJFixed_evaluation_closed Y T hT (𝟙 T) 0 R.toOriginalOver (I c))
  rw [Finset.sum_eq_single d]
  · obtain ⟨proper,U,π,hc,he,hp'⟩ := hp d
    let A := complexAlgebraicSpaceRealization.obj U
    let : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
    let : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
    obtain ⟨r,hrr,hg,hJ⟩ := (hd d proper U π hc).2 rfl
    rw [hp' w]
    exact bigJFixed_component_trace _ (fun _ _ => rfl) _ (he 0) _ (fun _ _ => rfl)
      (Point.continuousMap i) heq r hrr hg
      (fun y => eulerNormalizationTwistedCorrelator F hw V 3 0 ![y,1,1] 0) hJ w
  · intro c _ hne
    obtain ⟨proper,U,π,hc,he,hp'⟩ := hp c
    let A := complexAlgebraicSpaceRealization.obj U
    let : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
    let : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
    have hmiss := (hd c proper U π hc).1 hne
    rw [hp' w]
    apply bigJFixed_component_zero _ (fun _ _ => rfl) _ (he 0)
    exact hw' _ _ (he 0) (fun u t => (he 0 t u).symm) hmiss
  · simp

theorem bigJFixed_supported_pairing :
    ∀ (Y : SmoothProjectiveComplexVariety) [actY : ModObj (T₀).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T).X Y.over := liftedTorusModObj Y.over
      ∀ (F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over) [IsClosedImmersion i.left],
        IsTorusFixedComponent Y F i →
      ∀ {Wt : Finset ℤ} (hw : 0 ∉ Wt) (V : Wt → FiniteLocallyFreeSheaf F.scheme),
        IsNormalWeightDecomposition Y F i Wt V →
        letI : MulAction ℂˣ (ComplexPoint F.over) :=
          Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
        letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
          trivialTorusAction_continuousSMul (ComplexPoint F.over)
        ∀ (heq : ∀ (t : ℂˣ) (q : ComplexPoint F.over),
            Point.continuousMap i (t • q) = t • Point.continuousMap i q),
        let B := BorelCohomologyRing (ComplexPoint Y.over) ℂ
        let res := fun x : B => (borelTrivialActionPolynomialEquiv (ComplexPoint F.over)
          (fun _ _ => rfl)).symm (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap i) heq x)
        let supported := fun x : B =>
          ∀ (A : Type) [TopologicalSpace A] [MulAction ℂˣ A] [ContinuousSMul ℂˣ A]
            (g : C(A,ComplexPoint Y.over)) (hg : ∀ (t : ℂˣ) (v : A), g (t • v) = t • g v)
            (_hz : ∀ v, g v ∈ MulAction.fixedPoints ℂˣ (ComplexPoint Y.over)),
            (∀ v q, Point.map i q ≠ g v) → borelCohomologyRingPullback (R := ℂ) g hg x = 0
    ∀ {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F))
      {N : ℕ},
    letI : Module Λ B := Module.compHom B
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (b : Module.Basis (Fin N) Λ B) (bd : Fin N → B)
      (_hbd : ∀ i j, IsGeometricBorelDescendantValue Y 3 0 ![b j, bd i, 1] (fun _ => 0)
        (if i = j then 1 else 0))
      (P : B ≃ₗ[Λ] Module.Dual Λ B)
      (_hP : ∀ x y : B, IsGeometricBorelDescendantValue Y 3 0 ![x, y, 1] (fun _ => 0) (P x y))
    (value : Bool → ∀ n : ℕ, effectiveNumericalCurveClasses Y.over.hom →
      (Fin n → Fin N) → (Fin n → ℕ) → Laur)
    (_hp : IsBigJFixedPartition Y b value)
      (_hC : ∀ idx : Fin 3 → Fin N, ∃ p : Λ,
        IsGeometricBorelDescendantValue Y 3 0 (fun l => b (idx l)) (fun _ => 0) p ∧
        Polynomial.toLaurent p = value false 3 0 idx 0 + value true 3 0 idx 0)
      (v : CohomologyRing F),
      ∃ L : Module.Dual Λ B,
        (∀ x n, (L x).coeff n = cohomologyForm F (v * (res x).coeff n)) ∧
        P (∑ j, L (bd j) • b j) = L ∧
        (res (∑ j, L (bd j) • b j)).toLaurent = LaurentPolynomial.C v * gradedBundleEquivariantEulerClass F Wt V := by
  intro Y actY
  let : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T).X Y.over := liftedTorusModObj Y.over
  intro F i hi hf Wt hw V hV
  let : MulAction ℂˣ (ComplexPoint F.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  let : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint F.over)
  intro heq B res supported I _ _ φ N
  let : Module Λ B := Module.compHom B
    (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro b bd hbd P hP value hp hC v
  let E := borelTrivialActionPolynomialEquiv (ComplexPoint F.over) (fun _ _ => rfl)
  let R := E.symm.toRingHom.comp (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap i) heq).toRingHom
  obtain ⟨inv,hi',ht⟩ := bigJFixed_support_trace F hw V
  refine bigJFixed_basis_contraction Y F φ b bd hbd P hP (fun s idx => value s 3 0 idx 0)
    hC R.toAddMonoidHom (bigJFixed_pull_scalars _ (fun _ _ => rfl) _ heq) supported ?_
    _ inv hi' ?_ v
  · obtain ⟨c,hc⟩ := ((isTorusFixedComponent_iff Y F i).mp hf).2.2
    intro y
    obtain ⟨x,n,hx,hy⟩ := bigJFixed_laurent_lift Y.over (TopologicalSpace.dim Y.over.left)
      actY _ (fun _ _ => rfl) (Point.continuousMap i) heq
      (ComplexPoint.isEmbedding_map_of_closedImmersion i) c hc y
    refine ⟨x,n,?_,hy⟩
    intro A _ _ _ g hg hz ha
    apply hx A g hg hz
    intro z h
    obtain ⟨q,hq⟩ := (hc _).mp h
    exact ha z q hq
  · intro a u hu l
    obtain ⟨t,D,hD,actS,ha,m,E',r₁,r₀,hE,hr,hv,fin,J,x,L,coeff,χ,hx,hL,hb,hχ,Q,hq,hc⟩ :=
      bigJFixed_partition_integral Y b value hp
    have hs : supported (a*u) := by
      intro A _ _ _ g hg hz h
      rw [map_mul, hu A g hg hz h, mul_zero]
    have h := bigJFixed_constant_virtual Y F i hf hw V hV heq t D hD actS ha m E' r₁ r₀
      (@IsMarkedNaturalStableMapObstructionTheory.natural Y T _
        (CategoryTheory.Mod.scalarRestriction t.val.hom.hom Y.over) 1 (𝟙 T) 3 _ _ actS m E' hE)
      hr hv fin J x L coeff χ hx hL hb hχ Q hc (a*u) hs
    have hm : res (a*u) = res a * res u := map_mul R a u
    rw [hq, h]
    let eval := fun z : Polynomial (CohomologyRing F) =>
      (∑ j ∈ z.support, LaurentPolynomial.T (j : ℤ) *
        eulerNormalizationTwistedCorrelator F hw V 3 0 ![z.coeff j,1,1] 0).coeff l
    refine (congrArg eval hm).trans ?_
    exact ht (res a) (res u) l

end HodgeAtoms
