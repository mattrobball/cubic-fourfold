module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.inverse_metric
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_connected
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

/-- Specialize the inverse formula at one nonnilpotent component. Keep
the obstruction theory and the quotient lines realizing the same signed
metric table, including the rank on the fixed stack. -/
theorem bigJFixed_inverse_arm :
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
    ∃ (actS : DmStackGroupAction (G := (T).X) base.X base.toBase)
      (_ : actS.smul = groupSchemeActionProjectionPseudofunctor (T).X base)
      (mu : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
      (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) mu ambient.isDM.1 hS hGX hGS
        (inferInstance : Flat (T).X.hom))
      (r₁ r₀ : ℕ) (x : LocalizedEquivariantChow Q)
      (lines : Fin n → StackFiniteLocallyFreeModule (stackActionQuotient T ambient.stack ambient.action).X)
      (coeff : K₁ →+* Laur) (χ : ULift.{0} (Fin 1) →₀ ℤ),
      IsMarkedNaturalStableMapObstructionTheory Y T hT (𝟙 T) n β E ∧
      E.underlying.HasRanks r₁ r₀ ∧ (r₀ : ℤ) - r₁ = gwVirtualDimension Y n β ∧
      CoherentFixedComponentContribution 1 B₁ hX ambient.stack rfl ambient.isDM.1 hS
        ambient.action (degreeStableMapStrictSliceAction Y T hT n β) act hGX inc.equivariant
        E.underlying.presentation E.underlying.morphism E.sourceDescent.descentIso Q x ∧
      (∀ i, IsStableMapQuotientMarkedLine Y T hT n β (𝟙 T) i (lines i)) ∧
      ρ.val ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
        (Finsupp.single (ULift.up (0 : Fin 1)) (1 : ℤ)) =
        TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) χ ∧
      coeff (algebraMap _ K₁ (equivariantChowCharacterGenerator (r := 1) χ)) = LaurentPolynomial.T 1 ∧
      let pull := (stackActionQuotientMap T B₁ ambient.stack Q.action ambient.action inc.equivariant).left
      let N₀ := fun i => stackFiniteLocallyFree_pullback pull (lines i)
      let cap := fun i => localizedEquivariantChernCap Q (N₀ i) 1
      (∀ i y t, ((N₀ i).pullback y).rank t = 1) ∧
      ¬ IsNilpotent (cap (Fin.last m)) ∧
      ∃ (ψ : (Module.End K₁ (LocalizedEquivariantChow Q))ˣ)
        (proper : dmFiniteTypeProperStacks.IsProperStack X)
        (M : Over (AlgSpace.ofScheme.obj S)) (π : StackOver.Hom X (StackOver.ofAlgSpace M))
        (hπ : coarseModuliSpaceDMStack X hX.1 hX.2.1 hX.2.2 M.left π.left),
        ↑ψ = cap (Fin.last m) ∧
    let A := complexAlgebraicSpaceRealization.obj M
    let ev := fun (Z : Over S) (g : StackOver.Hom X Rep(Z)) =>
      (IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap Z (𝟙 _)).hom
        (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Z)).symm.toContinuousMap.comp
        (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hX π hπ g).val).hom
    ∃ (L : SmoothProjectiveComplexVariety) (D : ℕ) (a : L.over ⟶ F.over)
        (p : Fin m → (L.over ⟶ Y.over)) (h : StackOver.Hom X (schemeOverStack L.over))
        (P : Polynomial (OrdinaryCohomologyRing (ComplexPoint L.over) ℂ)),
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
    let R := Module.End K₁ (LocalizedEquivariantChow Q)
    let op := fun t : ℕ => (-1 : R)^(t+1) *
      (↑(ψ ^ (-(t : ℤ) - 1)) : R) * (List.ofFn fun a : Fin m => cap a.castSucc ^ k a).reverse.prod
    let val := fun t p => bigJFixed_componentScalar A
      (localizedTrivialActionBettiCycleClass 1 B₁ hX proper π hπ coeff (op t x))
      (Polynomial.map (ordinaryCohomologyPullback ℂ (ev L.over h)).toRingHom p)
    ∃ arm : ℕ → I → Laur, ∀ (t : ℕ) (r : I),
    val t (P * Polynomial.C (ordinaryCohomologyPullback ℂ (Point.continuousMap a) (φ r))) =
      (-1 : Laur)^(t+1) * arm t r ∧
    (-1 : Laur)^(t+1) * (∑ j, (-1 : Laur)^δ j *
      summand c (Fin.snoc (α := fun _ => Fin N) w j) k t * coord (bd j) r) =
    (-1 : Laur)^(t+1) * ∑ l, (-1 : Laur)^deg l *
      TensorProduct.rid ℂ Laur ((φ.coord r).lTensor Laur
        (equivariantEulerClass F hw V * (1 ⊗ₜ[ℂ] dualVectors F φ l))) * arm t l := by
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
    inc π₀ B₁ X hX f g map hend k w Q
  obtain ⟨_,actS,hactS,mu,E,r₁,r₀,hE,hr,hv,x,L,coeff,χ,hcoh,hL,hχ,hcoeff,hnil,hs⟩ := hg
  obtain ⟨ψ,hψ,proper,U,π,hπ,hev,ht⟩ := hs c hn
  refine ⟨actS,hactS,mu,E,r₁,r₀,x c,L,coeff,χ,hE,hr,hv,hcoh c,hL,hχ,hcoeff,?_⟩
  intro pull N₀ cap
  refine ⟨?_,fun hz => hn ((hnil c).mpr hz),ψ,proper,U,π,hπ,hψ,?_⟩
  · exact fun j => stackFiniteLocallyFree_pullback_rank pull (L j) 1
      (isStableMapQuotientMarkedLine_rank_one Y T hT n β (𝟙 T) j (L j) (hL j))
  exact bigJFixed_inverse_metric Y F i hf hw V hV heq φ b bd hbd δ hb deg hφ
    hT ρ m β π₀ inc proper π hπ g hend hev coeff (x c) cap ψ (summand c) ht k w
end HodgeAtoms
