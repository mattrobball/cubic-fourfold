module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.expansion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.last_pull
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

/-- One common fixed-stack presentation evaluates every polynomial last
insertion, with all earlier factors in the original order. -/
theorem bigJFixed_partition_insert (Y : SmoothProjectiveComplexVariety)
    [actY : ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] {N : ℕ}
    (basis : Fin N → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (value : Bool → ∀ n : ℕ, effectiveNumericalCurveClasses Y.over.hom →
      (Fin n → Fin N) → (Fin n → ℕ) → Laur)
    (hp : IsBigJFixedPartition Y basis value) :
  let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
  letI : Module (Polynomial ℂ) H := Module.compHom H
    (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  ∀ (m₀ : ℕ) (d : effectiveNumericalCurveClasses Y.over.hom),
  let n := m₀ + 1
  (d ≠ 0 ∨ 3 ≤ n) →
  let J := ↥(representedStableMapNumericalFiber Y d)
  ∃ h : J → Bool → (Fin m₀ → Fin N) → (Fin n → ℕ) → (Fin N → Polynomial ℂ) → Laur,
    (∀ side idx k (a : Fin N → Polynomial ℂ),
      (∑ l, value side n d (Fin.snoc (α := fun _ => Fin N) idx l) k * (a l).toLaurent) =
        ∑ j, h j side idx k a) ∧
    ∀ j : J,
    let β := j.val.2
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
        ∃ summand : C → (Fin m₀ → Fin N) → (Fin n → ℕ) → (Fin N → Polynomial ℂ) → Laur,
        let cap := fun c i => localizedEquivariantChernCap (F c)
          (stackFiniteLocallyFree_pullback (stackActionQuotientMap T (F c).stack X.stack
            (F c).action X.action (I c).equivariant).left (L i)) 1
        (∀ side idx k a, h j side idx k a = ∑ c,
          if decide (IsNilpotent (cap c (Fin.last m₀))) = side then summand c idx k a else 0) ∧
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
        let pull := fun l y => (borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
          (borelCohomologyRingPullback (R := ℂ) (ev l) (he l) y)
        ∀ idx k a, summand c idx k a =
          bigJFixed_componentScalar A
            (localizedTrivialActionBettiCycleClass 1 (I c).stack (I c).isDM proper π hc coeff
              (((List.ofFn fun i => cap c i ^ k i).reverse.prod) (x c)))
            ((List.ofFn fun l : Fin m₀ => pull l.castSucc (basis (idx l))).prod *
              pull (Fin.last m₀) (∑ l, a l • basis l)) := by
  intro H
  let : Module (Polynomial ℂ) H := Module.compHom H
    (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro m₀ d n hs J
  obtain ⟨g,hg,ht⟩ := (IsBigJFixedPartition_iff Y basis value).mp hp m₀ d hs
  let combine := fun (f : (Fin n → Fin N) → (Fin n → ℕ) → Laur)
      (idx : Fin m₀ → Fin N) (k : Fin n → ℕ) (a : Fin N → Polynomial ℂ) =>
    ∑ l, f (Fin.snoc (α := fun _ => Fin N) idx l) k * (a l).toLaurent
  refine ⟨fun j side => combine (g j side), ?_, ?_⟩
  · intro side idx k a
    unfold combine
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hg, Finset.sum_mul]
  intro j
  obtain ⟨u,R,hR,actS,ha,o,E,r₁,r₀,hE,hr,hv,fin,I,x,L,coeff,χ,hx,hL,hb,hχ,summand,hsu,htc⟩ := ht j
  refine ⟨u,R,hR,actS,ha,o,E,r₁,r₀,hE,hr,hv,fin,I,x,L,coeff,χ,hx,hL,hb,hχ,
    fun c => combine (summand c), ?_, ?_⟩
  · intro side idx k a
    simp only [combine, hsu, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    split
    · simp only
    · simp only [zero_mul, Finset.sum_const_zero]
  intro c
  obtain ⟨proper,U,π,hπ,he,hh⟩ := htc c
  refine ⟨proper,U,π,hπ,he,?_⟩
  let A := complexAlgebraicSpaceRealization.obj U
  letI : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
  letI : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
  intro pull idx k a
  unfold combine
  simp only [hh]
  conv_lhs =>
    enter [2,l,1,3]
    rw [List.ofFn_succ_last, List.prod_append, List.prod_singleton]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  exact bigJFixed_last_pull A (fun _ _ => rfl) _ (he (Fin.last m₀)) _
    (List.ofFn fun l : Fin m₀ => pull l.castSucc (basis (idx l))).prod basis a

end HodgeAtoms
