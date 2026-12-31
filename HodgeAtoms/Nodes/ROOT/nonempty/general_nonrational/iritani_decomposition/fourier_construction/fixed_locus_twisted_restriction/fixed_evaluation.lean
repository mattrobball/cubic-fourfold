module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.geometric_components.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coherent_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape_selected.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restricted_evaluation.api
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms
open HodgeAtoms.Stack

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

open scoped TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers

open Finset
open scoped Classical

open AlgebraicTopology.Singular Opposite TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms

local notation "Laur" => LaurentPolynomial ℂ
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "G(" k "," r ")" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- Evaluate a geometric fixed component by the virtual class of its weight-zero
obstruction theory, keeping the descent, Euler correction and descendant formula. -/
theorem bigJFixed_fixed_evaluation :
    ∀ (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T').X Y.over := liftedTorusModObj Y.over
      ∀ (F₀ : SmoothProjectiveComplexVariety) (i₀ : F₀.over ⟶ Y.over) [IsClosedImmersion i₀.left],
        IsTorusFixedComponent Y F₀ i₀ →
    ∀ b : {b : T' ⟶ T' // TauCeti.GroupScheme.IsIsogeny b},
    letI : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
    ∀ (hT : IsSplitTorusOver T') (m₀ : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over)),
    let n := m₀+1
    let X := stableMapEquivariantChowStack Y T' hT n β (𝟙 T')
    let M := X.toStackOver
    let act := (torusStableMapPostcompositionAction Y T' hT n β).descendedAction
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T' M X.isDM.1
    let hGS := (groupSchemeActionProduct_isDeligneMumford T' base (schemeStack_isDeligneMumford S)).isAlgebraicStack
    ∀ {Z : StackOver S} {toM : StackOver.Hom Z X.toStackOver}
      {c : ConnectedComponents (StackPoints Z.X)} (I : FixedComponentLocalizationInclusion X toM c),

    let F := I.stack
    let hF := I.isDM
    let Q := trivialEquivariantDMStack F hF 1
    ∀ (L : Fin n → StackFiniteLocallyFreeModule (stackActionQuotient T' X.stack X.action).X),
    (∀ i, IsStableMapQuotientMarkedLine Y T' hT n β (𝟙 T') i (L i)) →
    ∀ {actS : DmStackGroupAction (G := (T').X) base.X base.toBase}
      {m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS}
      (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m X.isDM.1 hS hGX hGS
        (inferInstance : Flat (T').X.hom)) {x : LocalizedEquivariantChow Q},
    CoherentFixedComponentContribution 1 F hF X.stack rfl X.isDM.1 hS
      X.action (degreeStableMapStrictSliceAction Y T' hT n β) act hGX I.equivariant
      E.underlying.presentation E.underlying.morphism E.sourceDescent.descentIso Q x →
    let G := Q.toStackOver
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
            toM (stableMapMarkedEvaluationOver Y T' hT n β (𝟙 T') i)
          let f := (coarseModuliFactorOver I.isDM π hc
            (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ I.component mark)).val
          cmp.symm.toContinuousMap.comp (complexAlgebraicSpaceRealization.map f).hom
        ∀ he : ∀ i (t : ℂˣ) (u : A), ev i (t • u) = t • ev i u,
        let pull := fun l y => (borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
          (borelCohomologyRingPullback (R := ℂ) (ev l) (he l) y)
        let pt := Over.mk (𝟙 S)
        let q := (yonedaGrp.obj T').singleObjSection.toFunctor.obj (op pt)
        let fam := fun x : I.stack.val.obj ⟨op pt⟩ =>
          (show MarkedMapObject Y.over.hom (𝟙 S) n from
            ((I.equivariant.app ⟨q⟩).toFunctor.obj x).obj)

    ∀ (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
      {N : ℕ} (basis : Fin N → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
      (z : BorelCohomologyRing (ComplexPoint Y.over) ℂ)
      (idx : Fin m₀ → Fin N) (k : Fin n → ℕ)
      (g : Σ t, effectiveNumericalCurveClasses F₀.over.hom × (Fin m₀ → Fin t) ×
        (Fin t → effectiveNumericalCurveClasses Y.over.hom)),
      (∃ w, IsBigJFixedShape Y F₀ i₀ (fam w) g) →
    let cap := fun i => localizedEquivariantChernCap Q
      (stackFiniteLocallyFree_pullback (stackActionQuotientMap T' Q.stack X.stack
        Q.action X.action I.equivariant).left (L i)) 1
    let word := (List.ofFn fun i => cap i ^ k i).reverse.prod
    let poly := (List.ofFn fun l : Fin m₀ => pull l.castSucc (basis (idx l))).prod *
      pull (Fin.last m₀) z
    let value := fun t => bigJFixed_componentScalar A
      (localizedTrivialActionBettiCycleClass 1 F hF proper π hc coeff (word t)) poly
    ∀ {summand : Laur}, (summand = if ∃ u q, Point.map i₀ q = ev (Fin.last m₀) u then value x else 0) →
    let K := DerivedCategory.Q.obj E.underlying.resolution
    let hX := X.isDM.1
    ∃ θ : Cell((groupSchemeActionProduct (T').X M).X, M.X;
        (coherentActionMorphism X.action).left, act.smul),
      ∃ desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of ℂ)) (G(ℂ,1)).X hF.1
        (trivialDmStackGroupAction (G(ℂ,1)) F)
        ((dmStackDerivedPullback (coherentActionUnderlyingMap (T') F
          (trivialCoherentAction (yonedaGrp.obj (T')) F.val) X.stack X.action I.equivariant).left hX hF.1).obj K)
        (groupSchemeActionProduct_isDeligneMumford (G(ℂ,1)) (OnBase F) hF.1)
        (smallEtaleHasDerivedCategory _)
        (groupSchemeActionTriple_isDeligneMumford (G(ℂ,1)) (OnBase F) hF.1)
        (smallEtaleHasDerivedCategory _),
      IsChangeGroupDescent (G := G(ℂ,1)) (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).hom.hom.hom F X.stack
        (coherentActionUnderlyingMap (T') F
          (trivialCoherentAction (yonedaGrp.obj (T')) F.val) X.stack X.action I.equivariant) act
        (coherentFixingCell (T') F X.stack X.action I.equivariant) θ hX hF.1 hGX
        (groupSchemeActionProduct_isDeligneMumford (G(ℂ,1)) (OnBase F) hF.1) K
        E.sourceDescent.descentIso desc.descentIso ∧
      let i := coherentActionUnderlyingMap T' F (trivialCoherentAction (yonedaGrp.obj T') F.val) X.stack X.action I.equivariant
      let out (Z : StackOver S) : StackOver.Hom Z base := StackOver.Hom.mk' Z.toBase (fun _ _ => rfl)
      let j : StackOver.Hom base base := 𝟙 base.toOver
      ∃ (hA : SmoothAlgebraicStackOfDimension base 0)
        (cell : (i.left ≫ (out M).left : (OnBase F).X.toSchPseudofunctor ⟶ base.X.toSchPseudofunctor) ≅
          (out (OnBase F)).left ≫ j.left)
        (C : RelativeDmCotangentPresentation (out (OnBase F)).left)
        (W : SplitTorusWeightSummandsObjData 1 F hF.1 ((dmStackDerivedPullback i.left hX hF.1).obj K) desc)
        (P : GlobalTwoTermPresentation (OnBase F).X hF.1 (W.summand 1)),
        let φ₀ := fixedFullObstructionWeightZeroMorphism (hX := hX) (hS := hS) (hB := hA.1)
          i.left j.left cell E.underlying.presentation C E.underlying.morphism W
        ∃ (h₀ : IsIso ((DerivedCategory.homologyFunctor _ 0).map φ₀))
          (h₁ : Epi ((DerivedCategory.homologyFunctor _ (-1)).map φ₀)),
          let E := @relativeObstructionTheoryOfTwoTermMorphism _ _ _ hF.1 hA.1 C _ P φ₀ h₀ h₁
          ∃ (r₁ r₀ : ℕ) (H : BehrendFantechiConeWitness (E := E) hF hA (out (OnBase F)) r₁ r₀)
            (d : _) (hd : IsTorsorQuotientCoconeEvaluation (𝟙 T') F F
              (trivialCoherentAction (yonedaGrp.obj T') F.val) (𝟙 _) d)
            (q : StackInGroupoids.Hom (stackActionQuotient T' Q.stack Q.action).X (OnBase F).X)
            (corr : Module.End (Localization (equivariantChowDenominators.{0} 1)) (LocalizedEquivariantChow Q))
            (v : rationalChowGroup (OnBase F).X (0 + (r₀ : ℤ) - r₁) →ₗ[ℚ] Laur),
            (∃ (d' : _) (hd' : IsTorsorQuotientCoconeEvaluation (𝟙 T') F F
              (trivialCoherentAction (yonedaGrp.obj T') F.val) (𝟙 _) d'),
              HEq q (trivialActionQuotientProjection T' F d' hd').left) ∧
            (∀ y, RestrictedMovingEulerCorrection 1 F hF ((dmStackDerivedPullback i.left hX hF.1).obj K)
              desc Q q y (corr y)) ∧
            (∀ ξ, v ξ = value (corr (localizedHomogeneousChowClass Q _
              (trivialEquivariantChowLift 1 F hF hd (0 + (r₀ : ℤ) - r₁) ξ)))) ∧
            summand = v (behrendFantechiVirtualClass hF hA (out (OnBase F)) E H) := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  intro F₀ i₀ hi hfix b
  have test := bigJFixed_shape_selected Y F₀ i₀ hfix b
  let : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
  refine fun hT m₀ β {Z} {toM} {c} I L hL {actS} {m} E {x} hx proper U π hc he coeff {N} basis z idx k g geom
    {summand} hs => ?_
  obtain ⟨w,hw⟩ := geom
  have hit := (test hT m₀ β I (L (Fin.last m₀)) (hL _) w g hw U π hc).2
  exact bigJFixed_coherent_evaluation E.sourceDescent hx proper π hc coeff _ _ (hs.trans (ite_eq_left hit))

end HodgeAtoms
