module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.inverse_arm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_evaluation
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.chern_word_ops
public noncomputable section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonObj MonoidalCategory
namespace HodgeAtoms
open QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ



local notation "Λ" => Polynomial ℂ

open MonoidalCategory CartesianMonoidalCategory QRR
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
open scoped TensorProduct

open AlgebraicTopology.Singular


open Stack TauCeti.AlgebraicGeometry.Spaces Opposite
open scoped Pseudofunctor.StrongTrans
set_option quotPrecheck false in
local notation "Rep(" V ")" => StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj V)



open scoped Classical


attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option cleanup.letToHave false
open scoped Bicategory
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _


set_option quotPrecheck false in
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor

set_option quotPrecheck false in
local notation "K₁" => Localization (equivariantChowDenominators.{0} 1)

set_option quotPrecheck false
local notation "Idx" => (Fin 1 →₀ ℤ)
local notation "Cap(" X ")" => Module.End K₁ (LocalizedEquivariantChow X)
local notation "ch" => TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
local notation "pt₀" => (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)
local notation "out(" F ")" => (StackOver.Hom.mk' (StackOver.ofSlice
  (F).val (F).property.1 (F).property.2).toBase (fun _ _ => rfl) :
  StackOver.Hom (StackOver.ofSlice (F).val (F).property.1 (F).property.2) pt₀)

/-- On any common refinement of the inverse arms, the selected branch
realizes its occupied coefficient and all signed evaluations with one
fixed cone and one marked target. -/
theorem bigJFixed_actual_arms :
    ∀ (Y : SmoothProjectiveComplexVariety) [_actY : ModObj (T₀).X Y.over],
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
    ∀ {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F))
      {N : ℕ},
    letI : Module Λ B := Module.compHom B
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (b : Module.Basis (Fin N) Λ B) (bd : Fin N → B)
      (_hbd : ∀ i j, IsGeometricBorelDescendantValue Y 3 0 ![b j, bd i, 1] (fun _ => 0)
        (if i = j then 1 else 0))
      (δ : Fin N → ℕ) (_hb : ∀ j k, k ≠ δ j → (b j) k = 0)
      (deg : I → ℕ) (_hφ : ∀ r, φ r ∈ DirectSum.summand ℂ (cohomologyPart F) (deg r)),
    let coord := fun x r => TensorProduct.rid ℂ Laur
      ((φ.coord r).lTensor Laur (TauCeti.toLaurentTensor ℂ (CohomologyRing F) (res x)))

    ∀ (hT : IsSplitTorusOver T) (ρ : {b : T ⟶ T // TauCeti.GroupScheme.IsIsogeny b})
      (m : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over)),
    letI : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction ρ.val.hom.hom Y.over
    let n := m + 1
    letI := (torusReparametrizations_isFiltered hT).1
    let basis := fun j => b j
    let ambient := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    ∀ (R : ReparametrizedHomotopyFixedData ambient.stack ambient.action),
    let K := ConnectedComponents (StackPoints R.stackOver.X)
    ∀ (inc₀ : ∀ c, FixedComponentLocalizationInclusion ambient R.toOriginalOver c)
      (nil : K → Prop) (summand : K → (Fin n → Fin N) → (Fin m → ℕ) → ℤ → Laur),
      let M := ambient.toStackOver
      let act := (torusStableMapPostcompositionAction Y T hT n β).descendedAction
      let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
      let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
      let hGX := groupSchemeActionProduct_isDeligneMumford T M ambient.isDM.1
      let hGS := (groupSchemeActionProduct_isDeligneMumford T base (schemeStack_isDeligneMumford S)).isAlgebraicStack
      let s := TorusReparametrizations.ofIsogeny (𝟙 T) hT (TauCeti.GroupScheme.isIsogeny_id T)
      let good :=
      (∀ U : (Over S)ᵒᵖ, (((stackUnderlying (Scheme.fppfTopology.over S)).map
        (R.colimit.cocone.leg s)).app ⟨U⟩).toFunctor.IsEquivalence) ∧
      ∃ (actS : DmStackGroupAction (G := (T).X) base.X base.toBase)
        (_ : actS.smul = groupSchemeActionProjectionPseudofunctor (T).X base)
        (mu : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
        (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) mu ambient.isDM.1 hS hGX hGS
          (inferInstance : Flat (T).X.hom))
        (r₁ r₀ : ℕ), IsMarkedNaturalStableMapObstructionTheory Y T hT (𝟙 T) n β E ∧
        E.underlying.HasRanks r₁ r₀ ∧
        let v := (r₀ : ℤ) - r₁
        v = gwVirtualDimension Y n β ∧
        let F := fun c => trivialEquivariantDMStack (inc₀ c).stack (inc₀ c).isDM 1
        ∃ (x : ∀ c, LocalizedEquivariantChow (F c))
          (L : Fin n → StackFiniteLocallyFreeModule (stackActionQuotient T ambient.stack ambient.action).X)
          (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
          (χ : ULift.{0} (Fin 1) →₀ ℤ),
          (∀ c, CoherentFixedComponentContribution 1 (inc₀ c).stack (inc₀ c).isDM ambient.stack rfl ambient.isDM.1 hS
            ambient.action (degreeStableMapStrictSliceAction Y T hT n β) act hGX (inc₀ c).equivariant
            E.underlying.presentation E.underlying.morphism E.sourceDescent.descentIso (F c) (x c)) ∧
          (∀ i, IsStableMapQuotientMarkedLine Y T hT n β (𝟙 T) i (L i)) ∧
          (ρ.val ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
            (Finsupp.single (ULift.up (0 : Fin 1)) (1 : ℤ))) =
            TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) χ ∧
          coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1))
            (equivariantChowCharacterGenerator (r := 1) χ)) = LaurentPolynomial.T 1 ∧
          let cap := fun c i => localizedEquivariantChernCap (F c)
            (stackFiniteLocallyFree_pullback (stackActionQuotientMap T (F c).stack ambient.stack
              (F c).action ambient.action (inc₀ c).equivariant).left (L i)) 1
          (∀ c, nil c ↔ IsNilpotent (cap c (Fin.last m))) ∧
          ∀ c : K, ¬ nil c →
          ∃ ψ : (Module.End (Localization (equivariantChowDenominators.{0} 1))
            (LocalizedEquivariantChow (F c)))ˣ,
          ↑ψ = cap c (Fin.last m) ∧
          let G := (F c).toStackOver
          ∃ (proper : dmFiniteTypeProperStacks.IsProperStack G)
            (U : Over (AlgSpace.ofScheme.obj S)) (π : StackOver.Hom G (StackOver.ofAlgSpace U))
            (hc : coarseModuliSpaceDMStack G (inc₀ c).isDM.1 (inc₀ c).isDM.2.1 (inc₀ c).isDM.2.2 U.left π.left),
          let A := complexAlgebraicSpaceRealization.obj U
          letI : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
          letI : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
          let p := (complexAlgebraicSpaceSchemeMap Y.over (𝟙 _)).hom
          let homeo := IsHomeomorph.homeomorph p (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y.over)
          let ev := fun i : Fin n =>
            let mark := @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
              R.toOriginalOver (stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) i)
            let f := (coarseModuliFactorOver (inc₀ c).isDM π hc
              (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ (inc₀ c).component mark)).val
            homeo.symm.toContinuousMap.comp (complexAlgebraicSpaceRealization.map f).hom
          ∃ he : ∀ i (t : ℂˣ) (u : A), ev i (t • u) = t • ev i u,
          ∀ idx k l, summand c idx k l =
            bigJFixed_componentScalar A
              (localizedTrivialActionBettiCycleClass 1 (inc₀ c).stack (inc₀ c).isDM proper π hc coeff
                ((↑(ψ ^ (-l - 1)) : Module.End (Localization (equivariantChowDenominators.{0} 1))
                  (LocalizedEquivariantChow (F c)))
                  (((List.ofFn fun i : Fin m => cap c i.castSucc ^ k i).reverse.prod) (x c))))
              ((List.ofFn fun i => (borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
                (borelCohomologyRingPullback (R := ℂ) (ev i) (he i) (basis (idx i)))).prod)
    good → ∀ c, ¬ nil c →
    let inc := inc₀ c
    let π₀ := R.toOriginalOver
    let B₁ := inc.stack
    let X := StackOver.ofSlice B₁.val B₁.property.1 B₁.property.2
    let hX := inc.isDM
    let f := fun j : Fin (m+1) =>
      cmp inc.component (cmp π₀ (stableMapMarkedEvaluationOver Y T hT (m+1) β (𝟙 T) j))
    ∀ (g : StackOver.Hom X Rep(F.over)),
    let map := StackOver.ofAlgSpaceMap ((Over.post AlgSpace.ofScheme).map i)
    (∀ U z, pt(map,U).obj (pt(g,U).obj z) = pt(f (Fin.last m),U).obj z) →
    ∀ (k : Fin m → ℕ) (w : Fin m → Fin N),
    let Q := trivialEquivariantDMStack B₁ hX 1
    ∀ (σ : T ⟶ T), TauCeti.GroupScheme.IsIsogeny σ →
    ∀ (e : K₁ →+* Laur) (ζ : ULift.{0} (Fin 1) →₀ ℤ),
    (σ ≫ ρ.val) ≫ ch (Finsupp.single (ULift.up (0 : Fin 1)) (1 : ℤ)) = ch ζ →
    e (algebraMap _ K₁ (equivariantChowCharacterGenerator (r := 1) ζ)) = LaurentPolynomial.T 1 →
    ∃ (p₀ : BigJAssembly.Arm B₁ hX m)
      (proper : dmFiniteTypeProperStacks.IsProperStack X)
      (M₁ : Over (AlgSpace.ofScheme.obj S)) (π : StackOver.Hom X (StackOver.ofAlgSpace M₁))
      (hπ : coarseModuliSpaceDMStack X hX.1 hX.2.1 hX.2.2 M₁.left π.left)
      (L : SmoothProjectiveComplexVariety) (D : ℕ) (a : L.over ⟶ F.over)
      (p : Fin m → (L.over ⟶ Y.over)) (h : StackOver.Hom X (schemeOverStack L.over))
      (P : Polynomial (OrdinaryCohomologyRing (ComplexPoint L.over) ℂ))
      (table : ℕ → I → Laur),
      Flat a.left ∧ (∃ l, SmoothOfRelativeDimension l a.left) ∧ IsProper a.left ∧ SmoothOfRelativeDimension D L.over.hom ∧
      (∀ V z, (pt(h,V).obj z).down.as ≫ a.left = (pt(g,V).obj z).down.as ∧
        ∀ i, (pt(h,V).obj z).down.as ≫ (p i).left = (pt(f i.castSucc,V).obj z).down.as) ∧
      P.map (ordinaryCohomologyParity (ComplexPoint L.over)).toRingEquiv.toRingHom =
        (-1 : ℂ)^(∑ i, δ (w i)) • P ∧
      (∀ {B : StackOver S} (hB : IsSeparatedDMFiniteType B)
        {M : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom B (StackOver.ofAlgSpace M))
        (hc : coarseModuliSpaceDMStack B hB.1 hB.2.1 hB.2.2 M.left π.left)
        (r : StackOver.Hom B Rep(L.over)) (e : Fin m → StackOver.Hom B Rep(Y.over)),
      let A := complexAlgebraicSpaceRealization.obj M
      letI : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
      letI : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
      let ev := fun (Z : Over S) (u : StackOver.Hom B Rep(Z)) =>
        (IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap Z (𝟙 _)).hom
          (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Z)).symm.toContinuousMap.comp
          (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hB π hc u).val).hom
      (∀ i z, (pt(r,⟨op S⟩).obj z).down.as ≫ (p i).left = (pt(e i,⟨op S⟩).obj z).down.as) →
      ∀ (he : ∀ i (t : ℂˣ) (x : A), ev Y.over (e i) (t • x) = t • ev Y.over (e i) x),
        P.map (ordinaryCohomologyPullback ℂ (ev L.over r)).toRingHom =
          (List.ofFn fun i => (borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
            (borelCohomologyRingPullback (R := ℂ) (ev Y.over (e i)) (he i) (b (w i)))).prod) ∧
    (∀ (t : ℕ) (r : I),
    (-1 : Laur)^(t+1) * (∑ j, (-1 : Laur)^δ j *
      summand c (Fin.snoc (α := fun _ => Fin N) w j) k t * coord (bd j) r) =
    (-1 : Laur)^(t+1) * ∑ l, (-1 : Laur)^deg l *
      TensorProduct.rid ℂ Laur ((φ.coord r).lTensor Laur
        (equivariantEulerClass F hw V * (1 ⊗ₜ[ℂ] dualVectors F φ l))) * table t l) ∧
    (let p := p₀
    let ev := (IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap L.over (𝟙 _)).hom
      (isHomeomorph_complexAlgebraicSpaceSchemeMap_id L.over)).symm.toContinuousMap.comp
      (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hX π hπ h).val).hom
    let pol := fun j => (P * Polynomial.C (ordinaryCohomologyPullback ℂ
      (Point.continuousMap a) (φ j))).map (ordinaryCohomologyPullback ℂ ev).toRingHom
    let scalar := bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj M₁)
    let z := localizedTrivialActionBettiCycleClass 1 B₁ hX proper π hπ
    let d := k
    let Z := trivialEquivariantDMStack B₁ hX 1
    let k := 0 + (p.r₀ : ℤ) - p.r₁
    let ξ := behrendFantechiVirtualClass hX p.hA out(B₁) p.O p.H
    let lift := localizedHomogeneousChowClass Z k (trivialEquivariantChowLift 1 B₁ hX p.hd k ξ)
    let B := p.B
    let ρ := p.rank
    let support := p.support
    let s := p.s
    let R := p.line
    let b := p.weight
    let pull := stackFiniteLocallyFree_pullback (trivialActionQuotientProjection T B₁ p.d p.hd).left
    let eu := fun B d w => localizedEquivariantChowCap Z (characterWeightEulerFactor Z (pull B) d w)
    let wt := fun i : Idx => Finsupp.embDomain
      (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
    let prod := fun (L : List Idx) (B : Idx → StackFiniteLocallyFreeModule X.X) (r : Idx → ℕ) =>
      (L.map fun i => eu (B i) (r i) (wt i)).prod
    let B₀ := B 0
    let W₁ := B (-1)
    let t₀ := ρ 0
    let t₁ := ρ (-1)
    let C₀ := Function.extend s B₀ (fun _ => stackFiniteLocallyFree_zero _)
    let C₁ := Function.extend s W₁ (fun _ => stackFiniteLocallyFree_zero _)
    let d₀ := Function.extend s t₀ (fun _ => 0)
    let d₁ := Function.extend s t₁ (fun _ => 0)
    0 ∉ support.map s ∧ (∀ i ∉ support.map s, d₀ i = 0 ∧ d₁ i = 0) ∧
    ∀ (U : List Idx), U.Nodup → 0 ∉ U → support.map s ⊆ U →
    (∀ i x t, ((C₀ i).pullback x).rank t = d₀ i) ∧
    (∀ i x t, ((C₁ i).pullback x).rank t = d₁ i) ∧
    ∃ y' : LocalizedEquivariantChow Z, prod U C₀ d₀ y' = prod U C₁ d₁ lift ∧
    let f := fun j => eu (stackFiniteLocallyFree_pullback (𝟙 X.X.toSchPseudofunctor)
      (R j)) 1 (b j)
    ∀ (ψ' : Cap(Z)ˣ), ↑ψ' = f (Fin.last m) →
    ∀ (t : ℕ) (j : I),
    let op' := (-1 : Cap(Z))^(t+1) * (↑(ψ' ^ (-(t : ℤ) - 1)) : Cap(Z)) *
      (List.ofFn fun i : Fin m => f i.castSucc ^ d i).reverse.prod
    scalar (z e (op' y')) (pol j) = (-1 : Laur)^(t+1) * table t j) ∧
    letI _conn : ConnectedSpace (StackPoints X.X) := bigJFixed_cap_connected inc.isComponent
    ∃ (actS : DmStackGroupAction (G := (T).X) base.X base.toBase)
      (_ : actS.smul = groupSchemeActionProjectionPseudofunctor (T).X base)
      (mu : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
      (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) mu ambient.isDM.1 hS hGX hGS
        (inferInstance : Flat (T).X.hom))
      (r₁ r₀ : ℕ) (x : LocalizedEquivariantChow Q)
      (lines : Fin n → StackFiniteLocallyFreeModule (stackActionQuotient T ambient.stack ambient.action).X)
      (coh : CoherentFixedComponentContribution 1 B₁ hX ambient.stack rfl ambient.isDM.1 hS
        ambient.action (degreeStableMapStrictSliceAction Y T hT n β) act hGX inc.equivariant
        E.underlying.presentation E.underlying.morphism E.sourceDescent.descentIso Q x),
      IsMarkedNaturalStableMapObstructionTheory Y T hT (𝟙 T) n β E ∧
      E.underlying.HasRanks r₁ r₀ ∧ (r₀ : ℤ) - r₁ = gwVirtualDimension Y n β ∧
      (∀ i, IsStableMapQuotientMarkedLine Y T hT n β (𝟙 T) i (lines i)) ∧
      let pull := (stackActionQuotientMap T B₁ ambient.stack Q.action ambient.action inc.equivariant).left
      BigJAssembly.ArmComparison E.sourceDescent coh σ
        (fun i => stackFiniteLocallyFree_pullback pull (lines i)) p₀ := by
  classical
  intro Y actY
  let : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let act : ModObj (T).X Y.over := liftedTorusModObj Y.over
  intro F i hi hf Wt hw V hV
  let : MulAction ℂˣ (ComplexPoint F.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  let : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint F.over)
  intro heq B res I _ _ φ N
  let : Module Λ B := Module.compHom B
    (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro b bd hbd δ hb deg hφ coord hT ρ m β
  let : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction ρ.val.hom.hom Y.over
  intro n basis ambient R K inc₀ nil summand M actM base hS hGX hGS s good hg c hn
    inc π₀ B₁ X hX f g map hend k w Q σ hσ e ζ hζ he
  obtain ⟨actS,ha,mu,E,r₁,r₀,x,lines,coeff,χ,hE,hr,hv,hcoh,hL,hχ,hcoeff,rank,nz,ψ,proper,
    M₁,π,hπ,hψ,L,D,a,p,h,P,flat,sm,pr,dim,hg,par,word,table,ht⟩ :=
    bigJFixed_inverse_arm Y F i hf hw V hV heq φ b bd hbd δ hb deg hφ
      hT ρ m β R inc₀ nil summand hg c hn g hend k w
  have hw' : σ ≫ ch χ = ch ζ := by rw [← hχ, ← Category.assoc, hζ]
  let conn : ConnectedSpace (StackPoints X.X) := bigJFixed_cap_connected inc.isComponent
  let ev := (IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap L.over (𝟙 _)).hom
    (isHomeomorph_complexAlgebraicSpaceSchemeMap_id L.over)).symm.toContinuousMap.comp
    (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hX π hπ h).val).hom
  let pol := fun j => (P * Polynomial.C (ordinaryCohomologyPullback ℂ
    (Point.continuousMap a) (φ j))).map (ordinaryCohomologyPullback ℂ ev).toRingHom
  obtain ⟨p₀,cmp₀,evals⟩ := bigJFixed_arm_evaluation (F := B₁) (hF := hX) E.sourceDescent
    hcoh proper π hπ coeff e σ hσ χ ζ hw' hcoeff he _ rank nz ψ hψ pol k table (fun t j => (ht t j).1)
  exact ⟨p₀,proper,M₁,π,hπ,L,D,a,p,h,P,table,flat,sm,pr,dim,hg,par,word,
    fun t j => (ht t j).2,evals,actS,ha,mu,E,r₁,r₀,x,lines,hcoh,hE,hr,hv,hL,cmp₀⟩
end HodgeAtoms
