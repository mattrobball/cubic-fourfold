module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape_components
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape_components
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape_selected.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.api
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
set_option backward.isDefEq.respectTransparency false
local notation "Laur" => LaurentPolynomial ℂ

/-- The geometric support may include additional components, but all of their
localization summands vanish. -/
theorem bigJFixed_geometric_components :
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
    ∃ b : {b : T' ⟶ T' // TauCeti.GroupScheme.IsIsogeny b},
    letI : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
    let X := stableMapEquivariantChowStack Y T' hT n β (𝟙 T')
    let M := X.toStackOver
    let act := (torusStableMapPostcompositionAction Y T' hT n β).descendedAction
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T' M X.isDM.1
    let hGS := (groupSchemeActionProduct_isDeligneMumford T' base (schemeStack_isDeligneMumford S)).isAlgebraicStack
    letI := (torusReparametrizations_isFiltered hT).1
    ∃ R : ReparametrizedHomotopyFixedData X.stack X.action,
    let s := TorusReparametrizations.ofIsogeny (𝟙 T') hT (TauCeti.GroupScheme.isIsogeny_id T')
    (∀ U : (Over S)ᵒᵖ, (((stackUnderlying (Scheme.fppfTopology.over S)).map
      (R.colimit.cocone.leg s)).app ⟨U⟩).toFunctor.IsEquivalence) ∧
    ∃ (actS : DmStackGroupAction (G := (T').X) base.X base.toBase)
      (_ : actS.smul = groupSchemeActionProjectionPseudofunctor (T').X base)
      (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
      (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m X.isDM.1 hS hGX hGS
        (inferInstance : Flat (T').X.hom))
      (r₁ r₀ : ℕ), IsMarkedNaturalStableMapObstructionTheory Y T' hT (𝟙 T') n β E ∧
      E.underlying.HasRanks r₁ r₀ ∧
      let v := (r₀ : ℤ) - r₁
      v = gwVirtualDimension Y n β ∧
      let C := ConnectedComponents (StackPoints R.stackOver.X)
      ∃ (_ : Fintype C) (I : ∀ c, FixedComponentLocalizationInclusion X R.toOriginalOver c),
      let F := fun c => trivialEquivariantDMStack (I c).stack (I c).isDM 1
      ∃ (x : ∀ c, LocalizedEquivariantChow (F c))
        (L : Fin n → StackFiniteLocallyFreeModule (stackActionQuotient T' X.stack X.action).X)
        (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
        (χ : ULift.{0} (Fin 1) →₀ ℤ),
        (∀ c, CoherentFixedComponentContribution 1 (I c).stack (I c).isDM X.stack rfl X.isDM.1 hS
          X.action (degreeStableMapStrictSliceAction Y T' hT n β) act hGX (I c).equivariant
          E.underlying.presentation E.underlying.morphism E.sourceDescent.descentIso (F c) (x c)) ∧
        (∀ i, IsStableMapQuotientMarkedLine Y T' hT n β (𝟙 T') i (L i)) ∧
        (b.val ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (ULift.up (0 : Fin 1)) (1 : ℤ))) =
          TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) χ ∧
        coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1))
          (equivariantChowCharacterGenerator (r := 1) χ)) = LaurentPolynomial.T 1 ∧
        ∃ summand : C → (Fin m₀ → Fin N) → (Fin n → ℕ) → Laur,
        let cap := fun c i => localizedEquivariantChernCap (F c)
          (stackFiniteLocallyFree_pullback (stackActionQuotientMap T' (F c).stack X.stack
            (F c).action X.action (I c).equivariant).left (L i)) 1
        ∃ eqv : B ≃ C,
          (∀ a, valC a = summand (eqv a) idx₀ k₀) ∧
        ∀ c : C,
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
        let pt := Over.mk (𝟙 S)
        let q := (yonedaGrp.obj T').singleObjSection.toFunctor.obj (op pt)
        let fam := fun x : (I c).stack.val.obj ⟨op pt⟩ =>
          (show MarkedMapObject Y.over.hom (𝟙 S) n from
            (((I c).equivariant.app ⟨q⟩).toFunctor.obj x).obj)
        let geom := ∃ w, IsBigJFixedShape Y F₀ i₀ (fam w) ⟨s₀,e₀,σ₀,d₁⟩
        (∀ a, eqv a = c → (useC a → geom) ∧ (geom → ¬useC a → valC a = 0)) ∧
        ∀ idx k, summand c idx k =
          if ∃ u q, Point.map i₀ q = ev (Fin.last m₀) u then
          bigJFixed_componentScalar A
            (localizedTrivialActionBettiCycleClass 1 (I c).stack (I c).isDM proper π hc coeff
              (((List.ofFn fun i => cap c i ^ k i).reverse.prod) (x c)))
            ((List.ofFn fun l : Fin m₀ => pull l.castSucc (basis (idx l))).prod *
              pull (Fin.last m₀) z) else 0 := by
  have hz (M : TopCat.{0}) (P : Polynomial (OrdinaryCohomologyRing M ℂ)) :
      bigJFixed_componentScalar M 0 P = 0 := by
    obtain ⟨L,hL⟩ := bigJFixed_component_linear M P
    exact (hL 0).symm.trans (map_zero L)
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  intro F₀ i₀ hi hfix N basis z m₀ β s₀ e₀ σ₀ d₁ idx₀ k₀ B useC valC data
  let n := m₀ + 1
  unfold bigJFixed_shapeComponents at data
  let hT : IsSplitTorusOver T' := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
  obtain ⟨b,hb⟩ := data
  have test := bigJFixed_shape_selected Y F₀ i₀ hfix b
  let : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
  let := (torusReparametrizations_isFiltered hT).1
  obtain ⟨R,heq,actS,ha,m,E,r₁,r₀,hE,hr,hv,fin,I,x,L,coeff,χ,hx,hL,hχ,hcoeff,
    summand,keys,eqv,hsel,hval,hc⟩ := hb
  let g := (⟨s₀,e₀,σ₀,d₁⟩ : Σ r : ℕ, effectiveNumericalCurveClasses F₀.over.hom ×
    (Fin m₀ → Fin r) × (Fin r → effectiveNumericalCurveClasses Y.over.hom))
  refine ⟨b,R,heq,actS,ha,m,E,r₁,r₀,hE,hr,hv,fin,I,x,L,coeff,χ,hx,hL,hχ,hcoeff,
    summand,eqv,hval,?_⟩
  intro c
  obtain ⟨proper,U,π,hπ,he,_,hk,hs⟩ := hc c
  refine ⟨proper,U,π,hπ,he,?_,hs⟩
  intro a ha
  have key := hsel a
  have val := hval a
  rw [ha] at key val
  refine ⟨fun hu => ((hk g).mp (key.mp hu)).2, ?_⟩
  rintro ⟨w,hw⟩ hno
  obtain ⟨hn,hit⟩ := test hT m₀ β (I c) (L (Fin.last m₀)) (hL _) w g hw U π hπ
  have hzero : x c = 0 := by
    by_contra hne
    exact hno (key.mpr ((hk g).mpr ⟨⟨hne,hn,hit⟩,w,hw⟩))
  rw [val, hs, ite_eq_left hit, hzero, map_zero, map_zero, hz]
end HodgeAtoms
