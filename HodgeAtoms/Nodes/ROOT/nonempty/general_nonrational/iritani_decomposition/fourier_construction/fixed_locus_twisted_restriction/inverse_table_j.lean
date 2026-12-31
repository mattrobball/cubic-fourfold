module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.expansion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.inverse_continuation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_ratio
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.jump_sum
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.chern_word_ops
public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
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

/-- For one numerical fibre index, extend the moving summand to all integer
cotangent powers, with the negative agreement and the finite recurrence. -/
theorem bigJFixed_inverse_table_j (Y : SmoothProjectiveComplexVariety)
    [actY : ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] {N : ℕ}
    (basis : Fin N → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (value : Bool → ∀ n : ℕ, effectiveNumericalCurveClasses Y.over.hom →
      (Fin n → Fin N) → (Fin n → ℕ) → Laur)
    (m₀ : ℕ) (d : effectiveNumericalCurveClasses Y.over.hom)
    (hs : d ≠ 0 ∨ 3 ≤ m₀ + 1)
    (hold : ↥(representedStableMapNumericalFiber Y d) → Bool →
      (Fin (m₀ + 1) → Fin N) → (Fin (m₀ + 1) → ℕ) → Laur)
    (hhold_pkg : ∀ j,
      let β := j.val.2
      let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
      ∃ b : {b : T ⟶ T // TauCeti.GroupScheme.IsIsogeny b},
      letI : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
      let X := stableMapEquivariantChowStack Y T hT (m₀ + 1) β (𝟙 T)
      let M := X.toStackOver
      let act := (torusStableMapPostcompositionAction Y T hT (m₀ + 1) β).descendedAction
      let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
      let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
      let hGX := groupSchemeActionProduct_isDeligneMumford T M X.isDM.1
      let hGS := (groupSchemeActionProduct_isDeligneMumford T base (schemeStack_isDeligneMumford S)).isAlgebraicStack
      letI := (torusReparametrizations_isFiltered hT).1
      ∃ R : ReparametrizedHomotopyFixedData X.stack X.action,
      let s := TorusReparametrizations.ofIsogeny (𝟙 T) hT (TauCeti.GroupScheme.isIsogeny_id T)
      (∀ U : (Over S)ᵒᵖ, (((stackUnderlying (Scheme.fppfTopology.over S)).map
        (R.colimit.cocone.leg s)).app ⟨U⟩).toFunctor.IsEquivalence) ∧
      ∃ (actS : DmStackGroupAction (G := (T).X) base.X base.toBase)
        (_ : actS.smul = groupSchemeActionProjectionPseudofunctor (T).X base)
        (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
        (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m X.isDM.1 hS hGX hGS
          (inferInstance : Flat (T).X.hom))
        (r₁ r₀ : ℕ), IsMarkedNaturalStableMapObstructionTheory Y T hT (𝟙 T) (m₀ + 1) β E ∧
        E.underlying.HasRanks r₁ r₀ ∧
        let v := (r₀ : ℤ) - r₁
        v = gwVirtualDimension Y (m₀ + 1) β ∧
        let C := ConnectedComponents (StackPoints R.stackOver.X)
        ∃ (_ : Fintype C) (I : ∀ c, FixedComponentLocalizationInclusion X R.toOriginalOver c),
        let F := fun c => trivialEquivariantDMStack (I c).stack (I c).isDM 1
        ∃ (x : ∀ c, LocalizedEquivariantChow (F c))
          (L : Fin (m₀ + 1) → StackFiniteLocallyFreeModule (stackActionQuotient T X.stack X.action).X)
          (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
          (χ : ULift.{0} (Fin 1) →₀ ℤ),
          (∀ c, CoherentFixedComponentContribution 1 (I c).stack (I c).isDM X.stack rfl X.isDM.1 hS
            X.action (degreeStableMapStrictSliceAction Y T hT (m₀ + 1) β) act hGX (I c).equivariant
            E.underlying.presentation E.underlying.morphism E.sourceDescent.descentIso (F c) (x c)) ∧
          (∀ i, IsStableMapQuotientMarkedLine Y T hT (m₀ + 1) β (𝟙 T) i (L i)) ∧
          (b.val ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
            (Finsupp.single (ULift.up (0 : Fin 1)) (1 : ℤ))) =
            TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) χ ∧
          coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1))
            (equivariantChowCharacterGenerator (r := 1) χ)) = LaurentPolynomial.T 1 ∧
          ∃ summand : C → (Fin (m₀ + 1) → Fin N) → (Fin (m₀ + 1) → ℕ) → Laur,
          let cap := fun c i => localizedEquivariantChernCap (F c)
            (stackFiniteLocallyFree_pullback (stackActionQuotientMap T (F c).stack X.stack
              (F c).action X.action (I c).equivariant).left (L i)) 1
          (∀ side idx k, hold j side idx k = ∑ c,
            if decide (IsNilpotent (cap c (Fin.last m₀))) = side then summand c idx k else 0) ∧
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
          let ev := fun i : Fin (m₀ + 1) =>
            let mark := @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
              R.toOriginalOver (stableMapMarkedEvaluationOver Y T hT (m₀ + 1) β (𝟙 T) i)
            let f := (coarseModuliFactorOver (I c).isDM π hc
              (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ (I c).component mark)).val
            cmp.symm.toContinuousMap.comp (complexAlgebraicSpaceRealization.map f).hom
          ∃ he : ∀ i (t : ℂˣ) (u : A), ev i (t • u) = t • ev i u,
          ∀ idx k, summand c idx k =
            bigJFixed_componentScalar A
              (localizedTrivialActionBettiCycleClass 1 (I c).stack (I c).isDM proper π hc coeff
                (((List.ofFn fun i => cap c i ^ k i).reverse.prod) (x c)))
              ((List.ofFn fun i => (borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
                (borelCohomologyRingPullback (R := ℂ) (ev i) (he i) (basis (idx i)))).prod))
    (j : ↥(representedStableMapNumericalFiber Y d)) :
    ∃ hj : (Fin (m₀ + 1) → Fin N) → (Fin m₀ → ℕ) → ℤ → Laur,
      (let β := j.val.2
let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
∃ b : {b : T ⟶ T // TauCeti.GroupScheme.IsIsogeny b},
letI : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
let X := stableMapEquivariantChowStack Y T hT (m₀ + 1) β (𝟙 T)
let M := X.toStackOver
let act := (torusStableMapPostcompositionAction Y T hT (m₀ + 1) β).descendedAction
let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
let hGX := groupSchemeActionProduct_isDeligneMumford T M X.isDM.1
let hGS := (groupSchemeActionProduct_isDeligneMumford T base (schemeStack_isDeligneMumford S)).isAlgebraicStack
letI := (torusReparametrizations_isFiltered hT).1
∃ R : ReparametrizedHomotopyFixedData X.stack X.action,
let s := TorusReparametrizations.ofIsogeny (𝟙 T) hT (TauCeti.GroupScheme.isIsogeny_id T)
(∀ U : (Over S)ᵒᵖ, (((stackUnderlying (Scheme.fppfTopology.over S)).map
  (R.colimit.cocone.leg s)).app ⟨U⟩).toFunctor.IsEquivalence) ∧
∃ (actS : DmStackGroupAction (G := (T).X) base.X base.toBase)
  (_ : actS.smul = groupSchemeActionProjectionPseudofunctor (T).X base)
  (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
  (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m X.isDM.1 hS hGX hGS
    (inferInstance : Flat (T).X.hom))
  (r₁ r₀ : ℕ), IsMarkedNaturalStableMapObstructionTheory Y T hT (𝟙 T) (m₀ + 1) β E ∧
  E.underlying.HasRanks r₁ r₀ ∧
  let v := (r₀ : ℤ) - r₁
  v = gwVirtualDimension Y (m₀ + 1) β ∧
  let C := ConnectedComponents (StackPoints R.stackOver.X)
  ∃ (_ : Fintype C) (I : ∀ c, FixedComponentLocalizationInclusion X R.toOriginalOver c),
  let F := fun c => trivialEquivariantDMStack (I c).stack (I c).isDM 1
  ∃ (x : ∀ c, LocalizedEquivariantChow (F c))
    (L : Fin (m₀ + 1) → StackFiniteLocallyFreeModule (stackActionQuotient T X.stack X.action).X)
    (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
    (χ : ULift.{0} (Fin 1) →₀ ℤ),
    (∀ c, CoherentFixedComponentContribution 1 (I c).stack (I c).isDM X.stack rfl X.isDM.1 hS
      X.action (degreeStableMapStrictSliceAction Y T hT (m₀ + 1) β) act hGX (I c).equivariant
      E.underlying.presentation E.underlying.morphism E.sourceDescent.descentIso (F c) (x c)) ∧
    (∀ i, IsStableMapQuotientMarkedLine Y T hT (m₀ + 1) β (𝟙 T) i (L i)) ∧
    (b.val ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
      (Finsupp.single (ULift.up (0 : Fin 1)) (1 : ℤ))) =
      TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) χ ∧
    coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1))
      (equivariantChowCharacterGenerator (r := 1) χ)) = LaurentPolynomial.T 1 ∧
    ∃ summand : C → (Fin (m₀ + 1) → Fin N) → (Fin m₀ → ℕ) → ℤ → Laur,
    let cap := fun c i => localizedEquivariantChernCap (F c)
      (stackFiniteLocallyFree_pullback (stackActionQuotientMap T (F c).stack X.stack
        (F c).action X.action (I c).equivariant).left (L i)) 1
    (∀ idx k l, hj idx k l = ∑ c,
      if IsNilpotent (cap c (Fin.last m₀)) then 0 else summand c idx k l) ∧
    ∀ c : C, ¬ IsNilpotent (cap c (Fin.last m₀)) →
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
    let cmp := IsHomeomorph.homeomorph p (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y.over)
    let ev := fun i : Fin (m₀ + 1) =>
      let mark := @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
        R.toOriginalOver (stableMapMarkedEvaluationOver Y T hT (m₀ + 1) β (𝟙 T) i)
      let f := (coarseModuliFactorOver (I c).isDM π hc
        (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ (I c).component mark)).val
      cmp.symm.toContinuousMap.comp (complexAlgebraicSpaceRealization.map f).hom
    ∃ he : ∀ i (t : ℂˣ) (u : A), ev i (t • u) = t • ev i u,
    ∀ idx k l, summand c idx k l =
      bigJFixed_componentScalar A
        (localizedTrivialActionBettiCycleClass 1 (I c).stack (I c).isDM proper π hc coeff
          ((↑(ψ ^ (-l - 1)) : Module.End (Localization (equivariantChowDenominators.{0} 1))
            (LocalizedEquivariantChow (F c)))
            (((List.ofFn fun i : Fin m₀ => cap c i.castSucc ^ k i).reverse.prod) (x c))))
        ((List.ofFn fun i => (borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
          (borelCohomologyRingPullback (R := ℂ) (ev i) (he i) (basis (idx i)))).prod)) ∧
      (∀ idx k l, l < 0 → hj idx k l =
        hold j false idx (Fin.snoc (α := fun _ => ℕ) k (-l - 1).toNat)) ∧
      (∀ idx k, ∃ (s : Finset ℕ) (c : ℕ → ℂ), ∀ l : ℤ,
        hj idx k l * LaurentPolynomial.T l =
          ∑ j ∈ s, c j • (hj idx k (l - ((j : ℤ) + 1)) *
            LaurentPolynomial.T (l - ((j : ℤ) + 1)))) := by
  obtain ⟨b, R, hR, actS, ha, o, E, r₁, r₀, hE, hr, hv, fin, I, x, L,
    coeff, χ₀, hx, hL, hb, hχ₀, summand_old, hsu, htc⟩ := hhold_pkg j
  letI := fin
  let T₀ := T
  let hT : IsSplitTorusOver T₀ := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
  let : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
  let X := stableMapEquivariantChowStack Y T₀ hT (m₀ + 1) j.val.2 (𝟙 T₀)
  let F := fun c => trivialEquivariantDMStack (I c).stack (I c).isDM 1
  let q := fun c => stackActionQuotientMap T₀ (F c).stack X.stack (F c).action X.action (I c).equivariant
  let M := fun c l => stackFiniteLocallyFree_pullback (q c).left (L l)
  let cap := fun c l => localizedEquivariantChernCap (F c) (M c l) 1
  letI := (torusReparametrizations_isFiltered hT).1
  have hc_key : ∀ c, ∃ summand_c : (Fin (m₀ + 1) → Fin N) → (Fin m₀ → ℕ) → ℤ → Laur,
      (∀ idx k l, l < 0 → summand_c idx k l =
        if IsNilpotent (cap c (Fin.last m₀)) then 0 else
          summand_old c idx (Fin.snoc (α := fun _ => ℕ) k (-l - 1).toNat)) ∧
      (∀ idx k l, IsNilpotent (cap c (Fin.last m₀)) → summand_c idx k l = 0) ∧
      (¬ IsNilpotent (cap c (Fin.last m₀)) →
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
          let cmp := IsHomeomorph.homeomorph p (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y.over)
          letI := (torusReparametrizations_isFiltered hT).1
          let ev := fun i : Fin (m₀ + 1) =>
            let mark := @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
              R.toOriginalOver (stableMapMarkedEvaluationOver Y T hT (m₀ + 1) j.val.2 (𝟙 T) i)
            let f := (coarseModuliFactorOver (I c).isDM π hc
              (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ (I c).component mark)).val
            cmp.symm.toContinuousMap.comp (complexAlgebraicSpaceRealization.map f).hom
          ∃ he : ∀ i (t : ℂˣ) (u : A), ev i (t • u) = t • ev i u,
          ∀ idx k l, summand_c idx k l =
            bigJFixed_componentScalar A
              (localizedTrivialActionBettiCycleClass 1 (I c).stack (I c).isDM proper π hc coeff
                ((↑(ψ ^ (-l - 1)) : Module.End (Localization (equivariantChowDenominators.{0} 1))
                  (LocalizedEquivariantChow (F c)))
                  (((List.ofFn fun i : Fin m₀ => cap c i.castSucc ^ k i).reverse.prod) (x c))))
              ((List.ofFn fun i => (borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
                (borelCohomologyRingPullback (R := ℂ) (ev i) (he i) (basis (idx i)))).prod)) ∧
      (∀ idx k, ∃ (s : Finset ℕ) (coeff : ℕ → ℂ), ∀ l : ℤ,
        summand_c idx k l * LaurentPolynomial.T l =
          ∑ j ∈ s, coeff j • (summand_c idx k (l - ((j : ℤ) + 1)) *
            LaurentPolynomial.T (l - ((j : ℤ) + 1)))) := by
    intro c
    obtain ⟨proper, U, π, hcU, he, hh_old⟩ := htc c
    by_cases hn : IsNilpotent (cap c (Fin.last m₀))
    · refine ⟨fun _ _ _ => 0, fun idx k l _ => by rw [if_pos hn],
        fun idx k l _ => rfl, fun h => absurd hn h,
        fun idx k => ⟨∅, fun _ => 0, fun l => by simp⟩⟩
    · letI := (torusReparametrizations_isFiltered hT).1
      have hM : ∀ x, ∀ t : x.base, ((M c (Fin.last m₀)).pullback x).rank t = 1 :=
        stackFiniteLocallyFree_pullback_rank (q c).left (L (Fin.last m₀)) 1
          (isStableMapQuotientMarkedLine_rank_one Y T₀ hT (m₀ + 1) j.val.2 (𝟙 T₀) _ _
            (hL (Fin.last m₀)))
      obtain ⟨V, χ', hχ', hV, hN, hcap⟩ :=
        bigJFixed_moving_cap X R.toOriginalOver c (I c) (M c (Fin.last m₀)) hM hn
      obtain ⟨ψ, hψ, hunit⟩ := bigJFixed_normalized_cap (F c) V hV χ' hχ' hN
      have hψcap : (ψ : Module.End (Localization (equivariantChowDenominators.{0} 1))
          (LocalizedEquivariantChow (F c))) = cap c (Fin.last m₀) := hψ.trans hcap.symm
      let tχ : (Localization (equivariantChowDenominators.{0} 1))ˣ :=
        (isUnit_algebraMap_characterGenerator hχ').unit
      obtain ⟨w, hw⟩ := bigJFixed_character_ratio coeff χ₀ χ' hχ' hχ₀
      have ht : coeff (tχ : Localization (equivariantChowDenominators.{0} 1)) =
          (w : ℂ) • LaurentPolynomial.T 1 := hw
      let C := Module.End (Localization (equivariantChowDenominators.{0} 1))
        (LocalizedEquivariantChow (F c))
      have hu : IsNilpotent (1 - ((Units.map (algebraMap _ C).toMonoidHom tχ⁻¹ * ψ) : C)) := by
        change IsNilpotent (1 - algebraMap _ C (↑tχ⁻¹ :
          Localization (equivariantChowDenominators.{0} 1)) * (ψ : C))
        rw [← Algebra.smul_def]
        exact hunit
      let A := complexAlgebraicSpaceRealization.obj U
      letI : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
      letI : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
      let p := (complexAlgebraicSpaceSchemeMap Y.over (𝟙 _)).hom
      let cmp := IsHomeomorph.homeomorph p
        (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y.over)
      let ev := fun i : Fin (m₀ + 1) =>
        let mark := @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
          R.toOriginalOver (stableMapMarkedEvaluationOver Y T hT (m₀ + 1) j.val.2 (𝟙 T) i)
        let f := (coarseModuliFactorOver (I c).isDM π hcU
          (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
            (I c).component mark)).val
        cmp.symm.toContinuousMap.comp (complexAlgebraicSpaceRealization.map f).hom
      let cl := localizedTrivialActionBettiCycleClass 1 (I c).stack (I c).isDM proper π hcU coeff
      refine ⟨fun idx k l => bigJFixed_componentScalar A
          (cl ((↑(ψ ^ (-l - 1)) : Module.End (Localization (equivariantChowDenominators.{0} 1))
              (LocalizedEquivariantChow (F c)))
            (((List.ofFn fun i : Fin m₀ => cap c i.castSucc ^ k i).reverse.prod) (x c))))
          ((List.ofFn fun i => (borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
            (borelCohomologyRingPullback (R := ℂ) (ev i) (he i) (basis (idx i)))).prod),
        ?_, ?_, ?_, ?_⟩
      · intro idx k l hl
        have hq : (-l - 1) = (((-l - 1).toNat : ℕ) : ℤ) :=
          (Int.toNat_of_nonneg (by omega)).symm
        have harg : (↑(ψ ^ (-l - 1)) : Module.End (Localization (equivariantChowDenominators.{0} 1))
              (LocalizedEquivariantChow (F c)))
            (((List.ofFn fun i : Fin m₀ => cap c i.castSucc ^ k i).reverse.prod) (x c)) =
            (((List.ofFn fun i : Fin (m₀ + 1) =>
                cap c i ^ (Fin.snoc (α := fun _ => ℕ) k (-l - 1).toNat) i).reverse.prod) (x c)) := by
          nth_rewrite 1 [hq]
          rw [zpow_natCast, Units.val_pow_eq_pow_val, hψcap]
          simp only [List.ofFn_succ', List.concat_eq_append, List.reverse_append,
            List.reverse_singleton, List.singleton_append, List.prod_cons,
            Fin.snoc_castSucc, Fin.snoc_last, Module.End.mul_apply]
        dsimp only
        rw [if_neg hn, hh_old idx (Fin.snoc (α := fun _ => ℕ) k (-l - 1).toNat), harg]
      · intro idx k l hnil
        exact absurd hnil hn
      · intro _
        exact ⟨ψ, hψcap, proper, U, π, hcU, he, fun idx k l => rfl⟩
      · intro idx k
        obtain ⟨Plin, hPlin⟩ := bigJFixed_component_linear A
          ((List.ofFn fun i => (borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
            (borelCohomologyRingPullback (R := ℂ) (ev i) (he i) (basis (idx i)))).prod)
        let P' : LocalizedEquivariantChow (F c) →+ Laur := Plin.toAddMonoidHom.comp cl
        have hP' : ∀ a y, P' (a • y) = coeff a * P' y := by
          intro a y
          change Plin (cl (a • y)) = coeff a * Plin (cl y)
          rw [show cl (a • y) = coeff a • cl y from
            localizedTrivialActionBettiCycleClass_smul 1 (I c).stack (I c).isDM proper π hcU
              coeff a y, map_smul, smul_eq_mul]
        have hsumm : ∀ l : ℤ, bigJFixed_componentScalar A
            (cl ((↑(ψ ^ (-l - 1)) : Module.End (Localization (equivariantChowDenominators.{0} 1))
                (LocalizedEquivariantChow (F c)))
              (((List.ofFn fun i : Fin m₀ => cap c i.castSucc ^ k i).reverse.prod) (x c))))
            ((List.ofFn fun i => (borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
              (borelCohomologyRingPullback (R := ℂ) (ev i) (he i) (basis (idx i)))).prod) =
            P' ((↑(ψ ^ (-l - 1)) : Module.End (Localization (equivariantChowDenominators.{0} 1))
                (LocalizedEquivariantChow (F c)))
              (((List.ofFn fun i : Fin m₀ => cap c i.castSucc ^ k i).reverse.prod) (x c))) := by
          intro l
          exact (hPlin _).symm
        obtain ⟨s, coeff_rec, hrec⟩ := bigJFixed_inverse_recurrence coeff tχ w ht ψ hu P' hP'
          (((List.ofFn fun i : Fin m₀ => cap c i.castSucc ^ k i).reverse.prod) (x c))
        refine ⟨s, coeff_rec, fun l => ?_⟩
        dsimp only
        simp only [hsumm]
        exact hrec l
  choose summand_new hsummand using hc_key
  refine ⟨fun idx k l => ∑ c, if IsNilpotent (cap c (Fin.last m₀)) then 0
      else summand_new c idx k l, ?_, ?_, ?_⟩
  · refine ⟨b, R, hR, actS, ha, o, E, r₁, r₀, hE, hr, hv, fin, I, x, L, coeff, χ₀, hx, hL, hb,
      hχ₀, summand_new, ?_, ?_⟩
    · intro idx k l
      rfl
    · intro c hn
      exact (hsummand c).2.2.1 hn
  · intro idx k l hl
    show (∑ c, if IsNilpotent (cap c (Fin.last m₀)) then 0 else summand_new c idx k l) =
      hold j false idx (Fin.snoc (α := fun _ => ℕ) k (-l - 1).toNat)
    rw [hsu false idx (Fin.snoc (α := fun _ => ℕ) k (-l - 1).toNat)]
    apply Finset.sum_congr rfl
    intro c _
    show (if IsNilpotent (cap c (Fin.last m₀)) then 0 else summand_new c idx k l) =
      (if decide (IsNilpotent (cap c (Fin.last m₀))) = false then
        summand_old c idx (Fin.snoc (α := fun _ => ℕ) k (-l - 1).toNat) else 0)
    by_cases hn : IsNilpotent (cap c (Fin.last m₀))
    · simp [hn]
    · rw [if_neg hn, (hsummand c).1 idx k l hl, if_neg hn,
        if_pos (show decide (IsNilpotent (cap c (Fin.last m₀))) = false by simp [hn])]
  · intro idx k
    have hrec_c : ∀ c ∈ (Finset.univ), ∃ (s : Finset ℕ) (coeff : ℕ → ℂ), ∀ l : ℤ,
        (if IsNilpotent (cap c (Fin.last m₀)) then 0 else summand_new c idx k l) *
            LaurentPolynomial.T l =
          ∑ j ∈ s, coeff j • ((if IsNilpotent (cap c (Fin.last m₀)) then 0 else
            summand_new c idx k (l - ((j : ℤ) + 1))) *
            LaurentPolynomial.T (l - ((j : ℤ) + 1))) := by
      intro c _
      by_cases hn : IsNilpotent (cap c (Fin.last m₀))
      · refine ⟨∅, fun _ => 0, fun l => by simp [hn]⟩
      · obtain ⟨s, coeff, hr⟩ := (hsummand c).2.2.2 idx k
        refine ⟨s, coeff, fun l => ?_⟩
        simp only [if_neg hn]
        exact hr l
    have hrec_all : ∃ (s : Finset ℕ) (coeff : ℕ → ℂ), ∀ l : ℤ,
        (∑ c, (if IsNilpotent (cap c (Fin.last m₀)) then 0 else
            summand_new c idx k l) * LaurentPolynomial.T l) =
          ∑ j ∈ s, coeff j • (∑ c, (if IsNilpotent (cap c (Fin.last m₀)) then 0 else
            summand_new c idx k (l - ((j : ℤ) + 1))) *
            LaurentPolynomial.T (l - ((j : ℤ) + 1))) := by
      exact @bigJFixed_jump_sum (LaurentPolynomial ℂ) _ _ (ConnectedComponents (StackPoints R.stackOver.X)) Finset.univ
        (fun c l => (if IsNilpotent (cap c (Fin.last m₀)) then 0 else
          summand_new c idx k l) * LaurentPolynomial.T l) hrec_c
    obtain ⟨s, coeff, hrec⟩ := hrec_all
    refine ⟨s, coeff, fun l => ?_⟩
    dsimp only
    simpa [Finset.sum_mul] using hrec l

end HodgeAtoms
