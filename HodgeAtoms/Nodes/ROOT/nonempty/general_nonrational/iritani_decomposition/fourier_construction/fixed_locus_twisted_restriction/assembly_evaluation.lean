module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_fixed.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_fixed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stable_matching_faithful
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.geometric_components.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.strict_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape_selected.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restricted_evaluation.api
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms.BigJAssembly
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


private theorem chooseFixedData {B : Type} {Z : StackOver S}
    {num : B ≃ ConnectedComponents (StackPoints Z.X)} {geom : B → Prop} {v : B → Laur}
    {P : ∀ a, (geom a → Fixed Z (num a)) → Prop} {goal : Prop}
    (useData : ∀ f : ∀ a, geom a → Fixed Z (num a),
      (∀ a h, v a = (f a h).v (f a h).V) → (∀ a, P a (f a)) → goal)
    (pick : ∀ a, ∃ f : geom a → Fixed Z (num a), (∀ h, v a = (f h).v (f h).V) ∧ P a f) : goal :=
  useData (fun a => (pick a).choose) (fun a => (pick a).choose_spec.1) (fun a => (pick a).choose_spec.2)

section
/-- The fixed obstruction complex and its moving correction realize the given component functional. -/
inductive ComponentEvaluation
    {F : FppfSliceStack (Spec (CommRingCat.of ℂ))} {hF : IsSeparatedDMFiniteType (OnBase F)}
    {X : FppfSliceStack (Spec (CommRingCat.of ℂ))}
    {hX : IsDeligneMumford (OnBase X).X}
    {hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of ℂ)))}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj (T')) X.val}
    {actStrict : StrictSliceGroupAction (T') X.val}
    {act : DmStackGroupAction (G := (T').X) (OnBase X).X (OnBase X).toBase}
    {hTX : IsDeligneMumford (groupSchemeActionProduct (T').X (OnBase X)).X}
    {hTTX : IsDeligneMumford (tripDom (G := (T').X) (OnBase X).toBase)}
    {α : (trivialCoherentAction (yonedaGrp.obj (T')) F.val).action ⟶ A.action}
    {D : RelativeDmCotangentPresentation (OnBase X).toBase}
    {K : DerivedCategory (DifferentialStackModules (OnBase X).X)} {φ : K ⟶ D.cotangentObject hX hS}
    (L : EquivariantActionGroupoidDescent (Spec (CommRingCat.of ℂ)) (T').X hX act K hTX
      (smallEtaleHasDerivedCategory _) hTTX (smallEtaleHasDerivedCategory _))
    {x : LocalizedEquivariantChow (trivialEquivariantDMStack F hF 1)}
    (_h : CoherentFixedComponentContribution 1 F hF X rfl hX hS A actStrict act hTX α D φ
      L.descentIso (trivialEquivariantDMStack F hF 1) x)
    (hproper : dmFiniteTypeProperStacks.IsProperStack (OnBase F))
    {M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of ℂ)))}
    (π : StackOver.Hom (OnBase F) (StackOver.ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack (OnBase F) hF.1 hF.2.1 hF.2.2 M.left π.left)
    (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
    (p : Polynomial (OrdinaryCohomologyRing (complexAlgebraicSpaceRealization.obj M) ℂ))
    (cap : Module.End (Localization (equivariantChowDenominators.{0} 1))
      (LocalizedEquivariantChow (trivialEquivariantDMStack F hF 1)))
    {R : StackOver S} {c : ConnectedComponents (StackPoints R.X)}
    (inc : StackOver.Hom (OnBase F) R) (hi : IsStackConnectedComponentInclusion inc.left c) : Fixed R c → Prop where
  | mk :
    ∀ θ : Cell((groupSchemeActionProduct (T').X (OnBase X)).X, (OnBase X).X;
        (coherentActionMorphism A).left, act.smul),
      IsStrictCoherentActionComparison A actStrict act.smul θ →
      ∀ desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of ℂ)) (G(ℂ,1)).X hF.1
        (trivialDmStackGroupAction (G(ℂ,1)) F)
        ((dmStackDerivedPullback (coherentActionUnderlyingMap (T') F
          (trivialCoherentAction (yonedaGrp.obj (T')) F.val) X A α).left hX hF.1).obj K)
        (groupSchemeActionProduct_isDeligneMumford (G(ℂ,1)) (OnBase F) hF.1)
        (smallEtaleHasDerivedCategory _)
        (groupSchemeActionTriple_isDeligneMumford (G(ℂ,1)) (OnBase F) hF.1)
        (smallEtaleHasDerivedCategory _),
      IsChangeGroupDescent (G := G(ℂ,1)) (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).hom.hom.hom F X
        (coherentActionUnderlyingMap (T') F
          (trivialCoherentAction (yonedaGrp.obj (T')) F.val) X A α) act
        (coherentFixingCell (T') F X A α) θ hX hF.1 hTX
        (groupSchemeActionProduct_isDeligneMumford (G(ℂ,1)) (OnBase F) hF.1) K
        L.descentIso desc.descentIso →
      ∀ (hA : SmoothAlgebraicStackOfDimension (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S) 0)
        (cell : ((coherentActionUnderlyingMap T' F (trivialCoherentAction (yonedaGrp.obj T') F.val) X A α).left ≫ (StackOver.Hom.mk' (OnBase X).toBase (fun _ _ => rfl) : StackOver.Hom (OnBase X) (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)).left : (OnBase F).X.toSchPseudofunctor ⟶ (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S).X.toSchPseudofunctor) ≅
          (StackOver.Hom.mk' (OnBase F).toBase (fun _ _ => rfl) : StackOver.Hom (OnBase F) (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)).left ≫ (𝟙 (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S).toOver : StackOver.Hom (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S) (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)).left)
        (C : RelativeDmCotangentPresentation (StackOver.Hom.mk' (OnBase F).toBase (fun _ _ => rfl) : StackOver.Hom (OnBase F) (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)).left)
        (W : SplitTorusWeightSummandsObjData 1 F hF.1 ((dmStackDerivedPullback (coherentActionUnderlyingMap T' F (trivialCoherentAction (yonedaGrp.obj T') F.val) X A α).left hX hF.1).obj K) desc)
        (P : GlobalTwoTermPresentation (OnBase F).X hF.1 (W.summand 1)),
        ∀ (h₀ : IsIso ((DerivedCategory.homologyFunctor _ 0).map (fixedFullObstructionWeightZeroMorphism (hX := hX) (hS := hS) (hB := hA.1) (coherentActionUnderlyingMap T' F (trivialCoherentAction (yonedaGrp.obj T') F.val) X A α).left (𝟙 (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S).toOver : StackOver.Hom (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S) (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)).left cell D C φ W)))
          (h₁ : Epi ((DerivedCategory.homologyFunctor _ (-1)).map (fixedFullObstructionWeightZeroMorphism (hX := hX) (hS := hS) (hB := hA.1) (coherentActionUnderlyingMap T' F (trivialCoherentAction (yonedaGrp.obj T') F.val) X A α).left (𝟙 (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S).toOver : StackOver.Hom (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S) (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)).left cell D C φ W))),
          ∀ (r₁ r₀ : ℕ) (H : BehrendFantechiConeWitness (E := @relativeObstructionTheoryOfTwoTermMorphism _ _ _ hF.1 hA.1 C _ P (fixedFullObstructionWeightZeroMorphism (hX := hX) (hS := hS) (hB := hA.1) (coherentActionUnderlyingMap T' F (trivialCoherentAction (yonedaGrp.obj T') F.val) X A α).left (𝟙 (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S).toOver : StackOver.Hom (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S) (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)).left cell D C φ W) h₀ h₁) hF hA (StackOver.Hom.mk' (OnBase F).toBase (fun _ _ => rfl) : StackOver.Hom (OnBase F) (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)) r₁ r₀)
            (d : _) (hd : IsTorsorQuotientCoconeEvaluation (𝟙 T') F F
              (trivialCoherentAction (yonedaGrp.obj T') F.val) (𝟙 _) d)
            (q : StackInGroupoids.Hom (stackActionQuotient T' (trivialEquivariantDMStack F hF 1).stack (trivialEquivariantDMStack F hF 1).action).X (OnBase F).X)
            (corr : Module.End (Localization (equivariantChowDenominators.{0} 1)) (LocalizedEquivariantChow (trivialEquivariantDMStack F hF 1)))
            (v : rationalChowGroup (OnBase F).X (0 + (r₀ : ℤ) - r₁) →ₗ[ℚ] Laur),
            (∃ (d' : _) (hd' : IsTorsorQuotientCoconeEvaluation (𝟙 T') F F
              (trivialCoherentAction (yonedaGrp.obj T') F.val) (𝟙 _) d'),
              HEq q (trivialActionQuotientProjection T' F d' hd').left) →
            (∀ y, RestrictedMovingEulerCorrection 1 F hF ((dmStackDerivedPullback (coherentActionUnderlyingMap T' F (trivialCoherentAction (yonedaGrp.obj T') F.val) X A α).left hX hF.1).obj K)
              desc (trivialEquivariantDMStack F hF 1) q y (corr y)) →
            (∀ ξ, v ξ = bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj M)
              (localizedTrivialActionBettiCycleClass 1 F hF hproper π hc coeff (cap (corr (localizedHomogeneousChowClass (trivialEquivariantDMStack F hF 1) _
              (trivialEquivariantChowLift 1 F hF hd (0 + (r₀ : ℤ) - r₁) ξ))))) p) →
            ComponentEvaluation L _h hproper π hc coeff p cap inc hi
              ⟨OnBase F,hF,inc,hi,hA,r₁,r₀,(@relativeObstructionTheoryOfTwoTermMorphism _ _ _ hF.1 hA.1 C _ P (fixedFullObstructionWeightZeroMorphism (hX := hX) (hS := hS) (hB := hA.1) (coherentActionUnderlyingMap T' F (trivialCoherentAction (yonedaGrp.obj T') F.val) X A α).left (𝟙 (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S).toOver : StackOver.Hom (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S) (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)).left cell D C φ W) h₀ h₁),H,v⟩

private theorem chooseComponent
    {F : FppfSliceStack (Spec (CommRingCat.of ℂ))} {hF : IsSeparatedDMFiniteType (OnBase F)}
    {X : FppfSliceStack (Spec (CommRingCat.of ℂ))}
    {hX : IsDeligneMumford (OnBase X).X}
    {hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of ℂ)))}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj (T')) X.val}
    {actStrict : StrictSliceGroupAction (T') X.val}
    {act : DmStackGroupAction (G := (T').X) (OnBase X).X (OnBase X).toBase}
    {hTX : IsDeligneMumford (groupSchemeActionProduct (T').X (OnBase X)).X}
    {hTTX : IsDeligneMumford (tripDom (G := (T').X) (OnBase X).toBase)}
    {α : (trivialCoherentAction (yonedaGrp.obj (T')) F.val).action ⟶ A.action}
    {D : RelativeDmCotangentPresentation (OnBase X).toBase}
    {K : DerivedCategory (DifferentialStackModules (OnBase X).X)} {φ : K ⟶ D.cotangentObject hX hS}
    (L : EquivariantActionGroupoidDescent (Spec (CommRingCat.of ℂ)) (T').X hX act K hTX
      (smallEtaleHasDerivedCategory _) hTTX (smallEtaleHasDerivedCategory _))
    {x : LocalizedEquivariantChow (trivialEquivariantDMStack F hF 1)}
    (_h : CoherentFixedComponentContribution 1 F hF X rfl hX hS A actStrict act hTX α D φ
      L.descentIso (trivialEquivariantDMStack F hF 1) x)
    (hproper : dmFiniteTypeProperStacks.IsProperStack (OnBase F))
    {M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of ℂ)))}
    (π : StackOver.Hom (OnBase F) (StackOver.ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack (OnBase F) hF.1 hF.2.1 hF.2.2 M.left π.left)
    (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
    (p : Polynomial (OrdinaryCohomologyRing (complexAlgebraicSpaceRealization.obj M) ℂ))
    (cap : Module.End (Localization (equivariantChowDenominators.{0} 1))
      (LocalizedEquivariantChow (trivialEquivariantDMStack F hF 1)))
    {summand : Laur}
    {R : StackOver S} {c : ConnectedComponents (StackPoints R.X)}
    (inc : StackOver.Hom (OnBase F) R) (hi : IsStackConnectedComponentInclusion inc.left c)
    (he : summand = bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj M)
      (localizedTrivialActionBettiCycleClass 1 F hF hproper π hc coeff (cap x)) p) :
    ∃ f : Fixed R c, summand = f.v f.V ∧
    ComponentEvaluation L _h hproper π hc coeff p cap inc hi f := by
  subst summand
  obtain ⟨θ,hθ,desc,hdesc,ht⟩ := bigJFixed_strict_descent L _h
  obtain ⟨hA,cell,C,W,P,h₀,h₁,t₁,t₀,H,d,hd,q,corr,v,hq,hm,hv,hval⟩ :=
    bigJFixed_restrictedEvaluation F hF hX hS _ D φ desc x ht hproper π hc coeff p cap
  refine ⟨⟨_,hF,inc,hi,hA,t₁,t₀,_,H,v⟩,?_,.mk θ hθ desc hdesc hA cell C W P h₀ h₁ t₁ t₀ H d hd q corr v hq hm hv⟩
  rw [Fixed.V_eq]
  exact hval

end

private theorem fixedSideOne :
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
        (inferInstance : Flat (T').X.hom)) {x : LocalizedEquivariantChow Q}
    (hx : CoherentFixedComponentContribution 1 F hF X.stack rfl X.isDM.1 hS
      X.action (degreeStableMapStrictSliceAction Y T' hT n β) act hGX I.equivariant
      E.underlying.presentation E.underlying.morphism E.sourceDescent.descentIso Q x),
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
    ∃ f : Fixed Z c, summand = f.v f.V ∧
      ComponentEvaluation E.sourceDescent hx proper π hc coeff poly word I.component I.isComponent f := by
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
  exact chooseComponent E.sourceDescent hx proper π hc coeff _ _ I.component I.isComponent
    (hs.trans (ite_eq_left hit))

/-- Choose the obstruction theory, virtual class and scalar on every fixed component of the given shape. -/
theorem fixedSide :
    ∀ (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T').X Y.over := liftedTorusModObj Y.over
      ∀ (F₀ : SmoothProjectiveComplexVariety) (i₀ : F₀.over ⟶ Y.over) [IsClosedImmersion i₀.left],
        IsTorusFixedComponent Y F₀ i₀ →
      ∀ {N : ℕ} (basis : Fin N → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
        (z : BorelCohomologyRing (ComplexPoint Y.over) ℂ)
        (m₀ : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
        {s₀ : ℕ} (e₀ : effectiveNumericalCurveClasses F₀.over.hom) (σ₀ : Fin m₀ → Fin s₀)
        (d₁ : Fin s₀ → effectiveNumericalCurveClasses Y.over.hom)
        (idx₀ : Fin m₀ → Fin N) (k₀ : Fin (m₀+1) → ℕ),
    ∀ (B : Type) (useC : B → Prop) (valC : B → Laur),
    bigJFixed_shapeComponents Y F₀ i₀ basis z m₀ β e₀ σ₀ d₁ idx₀ k₀ B useC valC →
    let n := m₀ + 1
    let hT : IsSplitTorusOver T' := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    ∀ {goal : Prop}, (∀ b : {b : T' ⟶ T' // TauCeti.GroupScheme.IsIsogeny b},
    letI : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
    let X := stableMapEquivariantChowStack Y T' hT n β (𝟙 T')
    let M := X.toStackOver
    let act := (torusStableMapPostcompositionAction Y T' hT n β).descendedAction
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T' M X.isDM.1
    let hGS := (groupSchemeActionProduct_isDeligneMumford T' base (schemeStack_isDeligneMumford S)).isAlgebraicStack
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ R : ReparametrizedHomotopyFixedData X.stack X.action,
    IsSeparatedDMFiniteType R.stackOver →
    (∀ V, Nonempty (R.toOriginalOver.left.app V).toFunctor.FullyFaithful) →
    let s := TorusReparametrizations.ofIsogeny (𝟙 T') hT (TauCeti.GroupScheme.isIsogeny_id T')
    (∀ U : (Over S)ᵒᵖ, (((stackUnderlying (Scheme.fppfTopology.over S)).map
      (R.colimit.cocone.leg s)).app ⟨U⟩).toFunctor.IsEquivalence) →
    ∀ (actS : DmStackGroupAction (G := (T').X) base.X base.toBase)
      (_ : actS.smul = groupSchemeActionProjectionPseudofunctor (T').X base)
      (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
      (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m X.isDM.1 hS hGX hGS
        (inferInstance : Flat (T').X.hom))
      (r₁ r₀ : ℕ), IsMarkedNaturalStableMapObstructionTheory Y T' hT (𝟙 T') n β E →
      E.underlying.HasRanks r₁ r₀ →
      let v := (r₀ : ℤ) - r₁
      v = gwVirtualDimension Y n β →
      let C := ConnectedComponents (StackPoints R.stackOver.X)
      ∀ (_ : Fintype C) (I : ∀ c, FixedComponentLocalizationInclusion X R.toOriginalOver c),
      let F := fun c => trivialEquivariantDMStack (I c).stack (I c).isDM 1
      ∀ (x : ∀ c, LocalizedEquivariantChow (F c))
        (L : Fin n → StackFiniteLocallyFreeModule (stackActionQuotient T' X.stack X.action).X)
        (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
        (χ : ULift.{0} (Fin 1) →₀ ℤ),
        ∀ hx : ∀ c, CoherentFixedComponentContribution 1 (I c).stack (I c).isDM X.stack rfl X.isDM.1 hS
          X.action (degreeStableMapStrictSliceAction Y T' hT n β) act hGX (I c).equivariant
          E.underlying.presentation E.underlying.morphism E.sourceDescent.descentIso (F c) (x c),
        (∀ i, IsStableMapQuotientMarkedLine Y T' hT n β (𝟙 T') i (L i)) →
        (b.val ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (ULift.up (0 : Fin 1)) (1 : ℤ))) =
          TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) χ →
        coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1))
          (equivariantChowCharacterGenerator (r := 1) χ)) = LaurentPolynomial.T 1 →
        ∀ summand : C → (Fin m₀ → Fin N) → (Fin n → ℕ) → Laur,
        let cap := fun c i => localizedEquivariantChernCap (F c)
          (stackFiniteLocallyFree_pullback (stackActionQuotientMap T' (F c).stack X.stack
            (F c).action X.action (I c).equivariant).left (L i)) 1
        ∀ eqv : B ≃ C,
          (∀ a, valC a = summand (eqv a) idx₀ k₀) →

    let pt := Over.mk (𝟙 S)
    let q₀ := (yonedaGrp.obj T').singleObjSection.toFunctor.obj (op pt)
    let g := (⟨s₀,e₀,σ₀,d₁⟩ : Σ t, effectiveNumericalCurveClasses F₀.over.hom × (Fin m₀ → Fin t) ×
      (Fin t → effectiveNumericalCurveClasses Y.over.hom))
    let geom := fun a => ∃ w : (I (eqv a)).stack.val.obj ⟨op pt⟩,
      IsBigJFixedShape Y F₀ i₀ (show MarkedMapObject Y.over.hom (𝟙 S) n from
        ((((I (eqv a)).equivariant.app ⟨q₀⟩).toFunctor.obj w).obj)) g
    (∀ a, useC a → geom a) →
    (∀ a, geom a → ¬useC a → valC a = 0) →
    (let evidence := fun a (fa : geom a → Fixed R.stackOver (eqv a)) =>
      let c := eqv a
        let G := (F c).toStackOver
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
            R.toOriginalOver (stableMapMarkedEvaluationOver Y T' hT n β (𝟙 T') i)
          let f := (coarseModuliFactorOver (I c).isDM π hc
            (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ (I c).component mark)).val
          cmp.symm.toContinuousMap.comp (complexAlgebraicSpaceRealization.map f).hom
        ∃ he : ∀ i (t : ℂˣ) (u : A), ev i (t • u) = t • ev i u,
        let pull := fun l y => (borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
          (borelCohomologyRingPullback (R := ℂ) (ev l) (he l) y)
        (∀ idx k, summand c idx k =
          if ∃ u q, Point.map i₀ q = ev (Fin.last m₀) u then
          bigJFixed_componentScalar A
            (localizedTrivialActionBettiCycleClass 1 (I c).stack (I c).isDM proper π hc coeff
              (((List.ofFn fun i => cap c i ^ k i).reverse.prod) (x c)))
            ((List.ofFn fun l : Fin m₀ => pull l.castSucc (basis (idx l))).prod *
              pull (Fin.last m₀) z) else 0) ∧
        ∀ h : geom a,
        let I := I c
        let word := (List.ofFn fun i => cap c i ^ k₀ i).reverse.prod
    let poly := (List.ofFn fun l : Fin m₀ => pull l.castSucc (basis (idx₀ l))).prod *
      pull (Fin.last m₀) z
    ComponentEvaluation E.sourceDescent (hx c) proper π hc coeff poly word I.component I.isComponent (fa h)
    ∃ f : ∀ a, geom a → Fixed R.stackOver (eqv a),
      (∀ a h, valC a = (f a h).v (f a h).V) ∧
      (∀ a, evidence a (f a))) → goal) → goal := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  intro F₀ i₀ hi hfix N basis z m₀ β s₀ e₀ σ₀ d₁ idx₀ k₀ B useC valC data n hT goal useData
  have ev := fixedSideOne Y F₀ i₀ hfix
  obtain ⟨b,hb⟩ := bigJFixed_geometric_components Y F₀ i₀ hfix basis z m₀ β e₀ σ₀ d₁ idx₀ k₀ B useC valC data
  let : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
  let := (torusReparametrizations_isFiltered hT).1
  refine hb.elim fun R zz =>
    zz.elim fun heq zz =>
    zz.elim fun actS zz =>
    zz.elim fun ha zz =>
    zz.elim fun m zz =>
    zz.elim fun E zz =>
    zz.elim fun r₁ zz =>
    zz.elim fun r₀ zz =>
    zz.elim fun hE zz =>
    zz.elim fun hr zz =>
    zz.elim fun hv zz =>
    zz.elim fun fin zz =>
    zz.elim fun I zz =>
    zz.elim fun x zz =>
    zz.elim fun L zz =>
    zz.elim fun coeff zz =>
    zz.elim fun χ zz =>
    zz.elim fun hx zz =>
    zz.elim fun hL zz =>
    zz.elim fun hχ zz =>
    zz.elim fun hcoeff zz =>
    zz.elim fun summand zz =>
    zz.elim fun eqv zz =>
    zz.elim fun hval hc => ?_
  have hR := bigJFixed_stable_matching_faithful Y n β R
  have step := useData b R hR.1 hR.2 heq actS ha m E r₁ r₀ hE hr hv fin I x L coeff χ hx hL hχ hcoeff
    summand eqv hval
  let pt := Over.mk (𝟙 S)
  let q₀ := (yonedaGrp.obj T').singleObjSection.toFunctor.obj (op pt)
  let g := (⟨s₀,e₀,σ₀,d₁⟩ : Σ t, effectiveNumericalCurveClasses F₀.over.hom × (Fin m₀ → Fin t) ×
      (Fin t → effectiveNumericalCurveClasses Y.over.hom))
  let geom := fun a => ∃ w : (I (eqv a)).stack.val.obj ⟨op pt⟩,
      IsBigJFixedShape Y F₀ i₀ (show MarkedMapObject Y.over.hom (𝟙 S) n from
        ((((I (eqv a)).equivariant.app ⟨q₀⟩).toFunctor.obj w).obj)) g
  have incl : ∀ a, useC a → geom a := by
    intro a
    refine (hc (eqv a)).elim fun _ z₁ => z₁.elim fun _ z₁ =>
      z₁.elim fun _ z₁ => z₁.elim fun _ z₁ => z₁.elim fun _ z₁ => z₁.elim fun hk _ => ?_
    exact (hk a rfl).1
  have zero : ∀ a, geom a → ¬useC a → valC a = 0 := by
    intro a
    refine (hc (eqv a)).elim fun _ z₁ => z₁.elim fun _ z₁ =>
      z₁.elim fun _ z₁ => z₁.elim fun _ z₁ => z₁.elim fun _ z₁ => z₁.elim fun hk _ => ?_
    exact (hk a rfl).2
  refine step incl zero ?_
  intro evidence
  refine chooseFixedData (geom := geom) (Z := R.stackOver) (num := eqv) (v := valC) (P := evidence) (fun f hf hf' => ⟨f,hf,hf'⟩) ?_
  · intro a
    refine (hc (eqv a)).elim fun proper z₁ => z₁.elim fun U z₁ =>
      z₁.elim fun π z₁ => z₁.elim fun hπ z₁ => z₁.elim fun he z₁ => z₁.elim fun _ hs => ?_
    by_cases hg : geom a
    · refine (ev b hT m₀ β (I (eqv a)) L hL E (hx (eqv a)) proper U π hπ he coeff basis z idx₀ k₀ g hg
          (hs idx₀ k₀)).elim fun f z₁ => z₁.elim fun hf info => ?_
      exact ⟨fun _ => f, fun _ => (hval a).trans hf,proper,U,π,hπ,he,hs,fun _ => info⟩
    · exact ⟨fun h => (hg h).elim,fun h => (hg h).elim,proper,U,π,hπ,he,hs,fun h => (hg h).elim⟩

end HodgeAtoms.BigJAssembly
