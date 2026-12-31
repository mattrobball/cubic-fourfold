module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.expansion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.last_pull
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.inverse.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.inverse_continuation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_ratio
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.jump_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.inverse_table_j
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

/-- Extend the moving part of a fixed partition to all integer cotangent powers, satisfying a finite recurrence after shifting by the Laurent parameter. -/
theorem bigJFixed_inverse_table (Y : SmoothProjectiveComplexVariety)
    [actY : ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] {N : ℕ}
    (basis : Fin N → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (value : Bool → ∀ n : ℕ, effectiveNumericalCurveClasses Y.over.hom →
      (Fin n → Fin N) → (Fin n → ℕ) → Laur)
    (hp : IsBigJFixedPartition Y basis value) :
  ∃ D : ∀ m : ℕ, effectiveNumericalCurveClasses Y.over.hom → (Fin (m+1) → Fin N) → (Fin m → ℕ) → ℤ → LaurentPolynomial ℂ,
    IsBigJFixedInverse Y basis D ∧
    ∀ (m : ℕ) d, (d ≠ 0 ∨ 3 ≤ m+1) → ∀ idx k,
      (∀ l : ℤ, l < 0 → D m d idx k l =
        value false (m+1) d idx (Fin.snoc (α := fun _ => ℕ) k (-l-1).toNat)) ∧
      ∃ (s : Finset ℕ) (c : ℕ → ℂ), ∀ l : ℤ,
        D m d idx k l * LaurentPolynomial.T l =
          ∑ j ∈ s, c j • (D m d idx k (l - ((j : ℤ)+1)) *
            LaurentPolynomial.T (l - ((j : ℤ)+1))) := by
  classical
  have key : ∀ (m₀ : ℕ) (d : effectiveNumericalCurveClasses Y.over.hom),
      (d ≠ 0 ∨ 3 ≤ m₀ + 1) →
      ∃ h : ↥(representedStableMapNumericalFiber Y d) →
          (Fin (m₀ + 1) → Fin N) → (Fin m₀ → ℕ) → ℤ → Laur,
        (∀ j,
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
        ∃ summand : C → (Fin (m₀ + 1) → Fin N) → (Fin m₀ → ℕ) → ℤ → Laur,
        let cap := fun c i => localizedEquivariantChernCap (F c)
          (stackFiniteLocallyFree_pullback (stackActionQuotientMap T (F c).stack X.stack
            (F c).action X.action (I c).equivariant).left (L i)) 1
        (∀ idx k l, h j idx k l = ∑ c,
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
        (∀ idx k l, l < 0 → (∑ j, h j idx k l) =
          value false (m₀ + 1) d idx (Fin.snoc (α := fun _ => ℕ) k (-l - 1).toNat)) ∧
        (∀ idx k, ∃ (s : Finset ℕ) (c : ℕ → ℂ), ∀ l : ℤ,
          (∑ j, h j idx k l) * LaurentPolynomial.T l =
            ∑ j ∈ s, c j • ((∑ j', h j' idx k (l - ((j : ℤ) + 1))) *
              LaurentPolynomial.T (l - ((j : ℤ) + 1)))) := by
    intro m₀ d hs
    obtain ⟨hold, hhold, hhold_pkg⟩ := (IsBigJFixedPartition_iff Y basis value).mp hp m₀ d hs
    choose hj hj_all using fun j => bigJFixed_inverse_table_j Y basis value m₀ d hs hold hhold_pkg j
    refine ⟨hj, fun j => (hj_all j).1, ?_, ?_⟩
    · intro idx k l hl
      rw [hhold false idx (Fin.snoc (α := fun _ => ℕ) k (-l - 1).toNat)]
      exact Finset.sum_congr rfl fun j _ => (hj_all j).2.1 idx k l hl
    · intro idx k
      obtain ⟨s, c, hrec⟩ := bigJFixed_jump_sum Finset.univ
        (fun j l => hj j idx k l * LaurentPolynomial.T l) (fun j _ => (hj_all j).2.2 idx k)
      refine ⟨s, c, fun l => ?_⟩
      simpa [Finset.sum_mul] using hrec l
  choose hnew hkey using key
  refine ⟨fun m₀ d idx k l => if hs : (d ≠ 0 ∨ 3 ≤ m₀ + 1) then ∑ j, hnew m₀ d hs j idx k l
    else 0, ?_, ?_⟩
  · rw [IsBigJFixedInverse_iff]
    intro m₀ d n hs
    refine ⟨hnew m₀ d hs, fun idx k l => dif_pos hs, fun j => ?_⟩
    exact (hkey m₀ d hs).1 j
  · intro m₀ d hs idx k
    refine ⟨fun l hl => ?_, ?_⟩
    · dsimp only
      rw [dif_pos hs]
      with_reducible exact (hkey m₀ d hs).2.1 idx k l hl
    · obtain ⟨s, c, hr⟩ := (hkey m₀ d hs).2.2 idx k
      refine ⟨s, c, fun l => ?_⟩
      dsimp only
      rw [dif_pos hs]
      with_reducible refine (hr l).trans ?_
      apply Finset.sum_congr rfl
      intro j _
      rw [dif_pos hs]

end HodgeAtoms
