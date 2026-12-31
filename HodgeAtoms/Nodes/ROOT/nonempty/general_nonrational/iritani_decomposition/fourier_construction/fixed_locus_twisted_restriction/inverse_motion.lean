module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_label
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.degree_property
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import Mathlib.Tactic.Choose
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
namespace HodgeAtoms
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

open Stack
open AlgebraicTopology.Singular TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

open scoped TensorProduct Classical
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
local notation "Laur" => LaurentPolynomial ℂ
set_option cleanup.letToHave false

/-- The last quotient line detects the selected moving arms. A lift along their
component inclusion has the prescribed degree on the entire base. -/
theorem bigJFixed_inverse_motion :
    ∀ (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T').X Y.over := liftedTorusModObj Y.over
      ∀ (F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over) [IsClosedImmersion i.left],
    ∀ {N : ℕ} (b : Fin N → BorelCohomologyRing (ComplexPoint Y.over) ℂ),
    let Param := {p : ℕ × ↥(effectiveNumericalCurveClasses Y.over.hom) // p.2 ≠ 0 ∨ 3 ≤ p.1 + 1}
    let m₁ := fun l : Param => l.val.1
    let J := fun l : Param => ↥(representedStableMapNumericalFiber Y l.val.2)
    let hT : IsSplitTorusOver T' := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ ρ : ∀ l, J l → {b : T' ⟶ T' // TauCeti.GroupScheme.IsIsogeny b},
    let Z := fun l (j : J l) =>
      letI : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction (ρ l j).val.hom.hom Y.over
      stableMapEquivariantChowStack Y T' hT (m₁ l+1) j.val.2 (𝟙 T')
    ∀ R : ∀ l j, ReparametrizedHomotopyFixedData (Z l j).stack (Z l j).action,
    let K := fun l j => ConnectedComponents (StackPoints (R l j).stackOver.X)
    let good := fun (l : Param) =>
      let m₀ := m₁ l
      let n := m₀ + 1
      let Z := Z l
      let ρ := ρ l
      let R := R l
      let K := K l
      let J := J l
      fun (j : J) (inc : ∀ c, FixedComponentLocalizationInclusion (Z j) (R j).toOriginalOver c)
          (nil : K j → Prop) (summand : K j → (Fin n → Fin N) → (Fin m₀ → ℕ) → ℤ → Laur) =>
      let β := j.val.2
      let basis := fun l => b l
      let b := ρ j
      let R := R j
      let I := inc
      letI : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
      let X := stableMapEquivariantChowStack Y T' hT n β (𝟙 T')
      let M := X.toStackOver
      let act := (torusStableMapPostcompositionAction Y T' hT n β).descendedAction
      let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
      let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
      let hGX := groupSchemeActionProduct_isDeligneMumford T' M X.isDM.1
      let hGS := (groupSchemeActionProduct_isDeligneMumford T' base (schemeStack_isDeligneMumford S)).isAlgebraicStack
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
          let cap := fun c i => localizedEquivariantChernCap (F c)
            (stackFiniteLocallyFree_pullback (stackActionQuotientMap T' (F c).stack X.stack
              (F c).action X.action (I c).equivariant).left (L i)) 1
          (∀ c, nil c ↔ IsNilpotent (cap c (Fin.last m₀))) ∧
          ∀ c : K j, ¬ nil c →
          ∃ ψ : (Module.End (Localization (equivariantChowDenominators.{0} 1))
            (LocalizedEquivariantChow (F c)))ˣ,
          ↑ψ = cap c (Fin.last m₀) ∧
          let G := (F c).toStackOver
          ∃ (proper : dmFiniteTypeProperStacks.IsProperStack G)
            (U : Over (AlgSpace.ofScheme.obj S)) (π : StackOver.Hom G (StackOver.ofAlgSpace U))
            (hc : coarseModuliSpaceDMStack G (I c).isDM.1 (I c).isDM.2.1 (I c).isDM.2.2 U.left π.left),
          let A := complexAlgebraicSpaceRealization.obj U
          letI : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
          letI : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
          let p := (complexAlgebraicSpaceSchemeMap Y.over (𝟙 _)).hom
          let homeo := IsHomeomorph.homeomorph p (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y.over)
          let ev := fun i : Fin n =>
            let mark := @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
              R.toOriginalOver (stableMapMarkedEvaluationOver Y T' hT n β (𝟙 T') i)
            let f := (coarseModuliFactorOver (I c).isDM π hc
              (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ (I c).component mark)).val
            homeo.symm.toContinuousMap.comp (complexAlgebraicSpaceRealization.map f).hom
          ∃ he : ∀ i (t : ℂˣ) (u : A), ev i (t • u) = t • ev i u,
          ∀ idx k l, summand c idx k l =
            bigJFixed_componentScalar A
              (localizedTrivialActionBettiCycleClass 1 (I c).stack (I c).isDM proper π hc coeff
                ((↑(ψ ^ (-l - 1)) : Module.End (Localization (equivariantChowDenominators.{0} 1))
                  (LocalizedEquivariantChow (F c)))
                  (((List.ofFn fun i : Fin m₀ => cap c i.castSucc ^ k i).reverse.prod) (x c))))
              ((List.ofFn fun i => (borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
                (borelCohomologyRingPullback (R := ℂ) (ev i) (he i) (basis (idx i)))).prod)
    ∀ (_fK : ∀ l j, Fintype (K l j))
      (inc : ∀ l j c, FixedComponentLocalizationInclusion (Z l j) (R l j).toOriginalOver c)
      (nil : ∀ l j, K l j → Prop)
      (H : ∀ l j, K l j → (Fin (m₁ l+1) → Fin N) → (Fin (m₁ l) → ℕ) → ℤ → Laur),
    (∀ l j, good l j (inc l j) (nil l j) (H l j)) →
    let X := fun l j c => StackOver.ofSlice (inc l j c).stack.val
      (inc l j c).stack.property.1 (inc l j c).stack.property.2
    let f := fun l (j : J l) (c : K l j) (a : Fin (m₁ l+1)) =>
      letI : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction (ρ l j).val.hom.hom Y.over
      cmp (inc l j c).component (cmp (R l j).toOriginalOver
        (stableMapMarkedEvaluationOver Y T' hT (m₁ l+1) j.val.2 (𝟙 T') a))
    let hit := fun l j c => ∃ (x : (X l j c).X.toSchPseudofunctor.obj ⟨op S⟩) (p : S ⟶ F.scheme),
      p ≫ i.left = (((f l j c (Fin.last (m₁ l))).left.app ⟨op S⟩).toFunctor.obj x).down.as
    let num := fun l j => (Fintype.equivFin (K l j)).symm
    let U := fun l => Σ j, {a : Fin (Fintype.card (K l j)) //
      ¬ nil l j (num l j a) ∧ hit l j (num l j a)}
    let idx := fun l (x : U l) => num l x.1 x.2.val
    let I := fun l (x : U l) => inc l x.1 (idx l x)
    (∀ l j, letI : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction (ρ l j).val.hom.hom Y.over
          let X := Z l j
          ∃ L : StackFiniteLocallyFreeModule (stackActionQuotient T' X.stack X.action).X,
            IsStableMapQuotientMarkedLine Y T' hT (m₁ l+1) j.val.2 (𝟙 T') (Fin.last (m₁ l)) L ∧
            ∀ c, let Q := trivialEquivariantDMStack (inc l j c).stack (inc l j c).isDM 1
                 nil l j c ↔ IsNilpotent (localizedEquivariantChernCap Q
                   (stackFiniteLocallyFree_pullback (stackActionQuotientMap T' Q.stack X.stack
                     Q.action X.action (inc l j c).equivariant).left L) 1)) ∧
    (∀ l (x : U l),
      letI : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction (ρ l x.1).val.hom.hom Y.over
      let H := Z l x.1
      let Q := trivialEquivariantDMStack (I l x).stack (I l x).isDM 1
      ∃ M : StackFiniteLocallyFreeModule (stackActionQuotient T' H.stack H.action).X,
      IsStableMapQuotientMarkedLine Y T' hT (m₁ l+1) x.1.val.2 (𝟙 T') (Fin.last _) M ∧
      ¬ IsNilpotent (localizedEquivariantChernCap Q
        (stackFiniteLocallyFree_pullback (stackActionQuotientMap T' Q.stack H.stack
          Q.action H.action (I l x).equivariant).left M) 1)) ∧
    ∀ (V : Over S) l (x : U l) (B : MarkedMapObject Y.over.hom V.hom (m₁ l+1)),
             (∃ y : (I l x).stack.val.obj ⟨op V⟩,
               Nonempty ((((sliceMapOfStackOverHom (F := (I l x).stack) (H := (Z l x.1).stack)
                 (cmp (I l x).component (R l x.1).toOriginalOver)).app ⟨op V⟩).toFunctor.obj y).obj ≅ B)) →
      markedMapDescendedDegreeOpen Y.structureMap (m₁ l+1) V B x.1.val.2 = ⊤ := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  intro F i hi N b Param m₁ J hT
  let := (torusReparametrizations_isFiltered hT).1
  intro ρ Z R K good ft inc nil H hg X f hit num U idx I
  have criterion :
    (∀ l j, letI : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction (ρ l j).val.hom.hom Y.over
          let X := Z l j
          ∃ L : StackFiniteLocallyFreeModule (stackActionQuotient T' X.stack X.action).X,
            IsStableMapQuotientMarkedLine Y T' hT (m₁ l+1) j.val.2 (𝟙 T') (Fin.last (m₁ l)) L ∧
            ∀ c, let Q := trivialEquivariantDMStack (inc l j c).stack (inc l j c).isDM 1
                 nil l j c ↔ IsNilpotent (localizedEquivariantChernCap Q
                   (stackFiniteLocallyFree_pullback (stackActionQuotientMap T' Q.stack X.stack
                     Q.action X.action (inc l j c).equivariant).left L) 1)) := by
    intro l j
    obtain ⟨_,_,_,_,_,_,_,_,_,_,L,_,_,_,hL,_,_,hn,_⟩ := (hg l j).2
    exact ⟨L (Fin.last _),hL _,hn⟩
  refine ⟨criterion,?_,?_⟩
  · intro l x
    obtain ⟨L,hL,hn⟩ := criterion l x.1
    exact ⟨L,hL,fun h => x.2.property.1 ((hn (idx l x)).mpr h)⟩
  · intro V l x B lift
    obtain ⟨y,⟨e⟩⟩ := lift
    let p := sliceMapOfStackOverHom (F := (I l x).stack) (H := (Z l x.1).stack)
      (cmp (I l x).component (R l x.1).toOriginalOver)
    have hp := ((p.app ⟨op V⟩).toFunctor.obj y).property
    have hc := degreeStableMapProperty_closedUnderIso Y (m₁ l+1) x.1.val.2 ⟨op V⟩
    exact degreeStableMapProperty_degree (hc.of_iso e hp)
end HodgeAtoms
