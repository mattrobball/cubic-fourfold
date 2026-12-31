module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.constant_evaluation.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.degree_zero_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators.fiber_zero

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


/-- The complete degree-zero three-point table is the unfiltered sum on the
fixed components with no cotangent caps and a single ordered product insertion. -/
theorem bigJFixed_partition_three (Y : SmoothProjectiveComplexVariety)
    [actY : ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] {N : ℕ}
    (basis : Fin N → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (value : Bool → ∀ n : ℕ, effectiveNumericalCurveClasses Y.over.hom →
      (Fin n → Fin N) → (Fin n → ℕ) → Laur)
    (hp : IsBigJFixedPartition Y basis value) :
    let n := 3
    let β : IntegralSingularHomology 2 (ComplexPoint Y.over) := 0
    let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    ∃ b : {b : T ⟶ T // TauCeti.GroupScheme.IsIsogeny b},
    letI : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    let M := X.toStackOver
    let act := (torusStableMapPostcompositionAction Y T hT n β).descendedAction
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
      (r₁ r₀ : ℕ), IsMarkedNaturalStableMapObstructionTheory Y T hT (𝟙 T) n β E ∧
      E.underlying.HasRanks r₁ r₀ ∧
      let v := (r₀ : ℤ) - r₁
      v = gwVirtualDimension Y n β ∧
      let C := ConnectedComponents (StackPoints R.stackOver.X)
      ∃ (_ : Fintype C) (I : ∀ c, FixedComponentLocalizationInclusion X R.toOriginalOver c),
      let F := fun c => trivialEquivariantDMStack (I c).stack (I c).isDM 1
      ∃ (x : ∀ c, LocalizedEquivariantChow (F c))
        (L : Fin n → StackFiniteLocallyFreeModule (stackActionQuotient T X.stack X.action).X)
        (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
        (χ : ULift.{0} (Fin 1) →₀ ℤ),
        (∀ c, CoherentFixedComponentContribution 1 (I c).stack (I c).isDM X.stack rfl X.isDM.1 hS
          X.action (degreeStableMapStrictSliceAction Y T hT n β) act hGX (I c).equivariant
          E.underlying.presentation E.underlying.morphism E.sourceDescent.descentIso (F c) (x c)) ∧
        (∀ i, IsStableMapQuotientMarkedLine Y T hT n β (𝟙 T) i (L i)) ∧
        (b.val ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (ULift.up (0 : Fin 1)) (1 : ℤ))) =
          TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) χ ∧
        coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1))
          (equivariantChowCharacterGenerator (r := 1) χ)) = LaurentPolynomial.T 1 ∧
        ∃ summand : C → (Fin 3 → Fin N) → Laur,
        (∀ idx, value false 3 0 idx 0 + value true 3 0 idx 0 = ∑ c, summand c idx) ∧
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
            R.toOriginalOver (stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) i)
          let f := (coarseModuliFactorOver (I c).isDM π hc
            (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ (I c).component mark)).val
          cmp.symm.toContinuousMap.comp (complexAlgebraicSpaceRealization.map f).hom
        ∃ he : ∀ i (t : ℂˣ) (u : A), ev i (t • u) = t • ev i u,
        ∀ idx, summand c idx =
          bigJFixed_componentScalar A
            (localizedTrivialActionBettiCycleClass 1 (I c).stack (I c).isDM proper π hc coeff (x c))
            ((borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
              (borelCohomologyRingPullback (R := ℂ) (ev 0) (he 0)
                (basis (idx 0) * basis (idx 1) * basis (idx 2)))) := by
  have h0 : (0,0) ∈ representedStableMapNumericalFiber Y 0 := by
    refine (mem_representedStableMapNumericalFiber Y 0 _).mpr ⟨?_,rfl⟩
    apply (Set.Finite.mem_toFinset (representedStableMapHomologyClasses_finite Y 0)).mp
    rw [fiber_zero Y]
    exact Finset.mem_singleton_self _
  let j : representedStableMapNumericalFiber Y 0 := ⟨(0,0),h0⟩
  obtain ⟨h, hsum, ht⟩ := hp 2 0 (Or.inr le_rfl)
  have hs (s : Bool) (idx : Fin 3 → Fin N) : value s 3 0 idx 0 = h j s idx 0 := by
    rw [hsum, Finset.sum_eq_single j]
    · exact fun z _ hz => (hz (Subtype.ext (representedStableMapNumericalFiber_zero Y z))).elim
    · exact fun hn => (hn (Finset.mem_univ _)).elim
  specialize ht j
  obtain ⟨b,R,hR,actS,ha,m,E,r₁,r₀,hE,hr,hv,fin,I,x,L,coeff,χ,hx,hL,hb,hχ,summand,hsu,hc⟩ := ht
  refine ⟨b,R,hR,actS,ha,m,E,r₁,r₀,hE,hr,hv,fin,I,x,L,coeff,χ,hx,hL,hb,hχ,
    fun c idx => summand c idx 0, ?_, ?_⟩
  · intro idx
    rw [hs, hs, hsu, hsu, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    split <;> simp_all only [Bool.not_eq_false, Bool.false_eq_true, ite_true, ite_false,
      add_zero, zero_add]
  · intro c
    obtain ⟨proper,U,π,hπ,he,hh⟩ := hc c
    refine ⟨proper,U,π,hπ,?_⟩
    intro A p cmp ev
    let : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
    have hev (i : Fin 3) : ev i = ev 0 := by
      unfold ev
      rw [bigJFixed_constant_evaluation Y T _ 3 (𝟙 T) i 0]
    let : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
    let : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
    have he' : ∀ i (t : ℂˣ) (u : A), ev i (t • u) = t • ev i u := he
    have hpull (i : Fin 3) : borelCohomologyRingPullback (R := ℂ) (ev i) (he' i) =
        borelCohomologyRingPullback (R := ℂ) (ev 0) (he' 0) := by
      congr 1
      exact hev i
    refine ⟨he', fun idx => (hh idx 0).trans ?_⟩
    simp only [Pi.zero_apply, pow_zero, List.ofFn_succ, List.ofFn_zero, List.reverse_cons,
      List.reverse_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one,
      one_apply_eq_self, map_mul, mul_assoc]
    erw [hpull 1, hpull 2]
    rfl

end HodgeAtoms
