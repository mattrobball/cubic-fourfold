module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition_three.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_contract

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



local notation "Λ" => Polynomial ℂ

theorem bigJFixed_three_contract {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] {N : ℕ} {Idx : Type*} [Fintype Idx] :
    let B := BorelCohomologyRing Y ℂ
    letI : Module Λ B := Module.compHom B (Polynomial.aeval (R := ℂ) (borelLambda Y ℂ)).toRingHom
    ∀ (b : Module.Basis (Fin N) Λ B) (P : Idx → B →+ Laur)
      (_hp : ∀ i, ∀ p : Λ, ∀ x : B, P i (p • x) = p.toLaurent * P i x)
      (v : (Fin 3 → Fin N) → Laur)
      (_hv : ∀ idx, v idx = ∑ c, P c (b (idx 0) * b (idx 1) * b (idx 2)))
      (x y : B),
    (∑ i, ∑ j, ∑ k, Polynomial.toLaurent (b.repr x i * b.repr y j * b.repr 1 k) *
      v ![i,j,k]) = ∑ c, P c (x*y) := by
  intro B
  let : Module Λ B := Module.compHom B (Polynomial.aeval (R := ℂ) (borelLambda Y ℂ)).toRingHom
  intro b P hp v hv x y
  have h (p : Λ) (a : B) : (∑ c, P c) (p • a) = p.toLaurent * (∑ c, P c) a := by
    simp only [AddMonoidHom.finsetSum_apply, hp, Finset.mul_sum]
  have ht := bigJFixed_component_contract b (∑ c, P c) h x y
  simp only [hv, AddMonoidHom.finsetSum_apply] at ht ⊢
  exact ht

/-- The contraction of the two tables is the sum of the uncapped geometric
component functionals on the single product of the two inputs. -/
theorem bigJFixed_partition_integral (Y : SmoothProjectiveComplexVariety)
    [actY : ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] {N : ℕ}
    :
    let B := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module Λ B := Module.compHom B
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (basis : Module.Basis (Fin N) Λ B)
    (value : Bool → ∀ n : ℕ, effectiveNumericalCurveClasses Y.over.hom →
      (Fin n → Fin N) → (Fin n → ℕ) → Laur)
    (_hp : IsBigJFixedPartition Y basis value),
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
        ∃ P : C → B →+ Laur,
        (∀ a u : B, (∑ i, ∑ j, ∑ k,
          Polynomial.toLaurent (basis.repr a i * basis.repr u j * basis.repr 1 k) *
          (value false 3 0 ![i,j,k] 0 + value true 3 0 ![i,j,k] 0)) = ∑ c, P c (a*u)) ∧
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
        ∀ w, P c w =
          bigJFixed_componentScalar A
            (localizedTrivialActionBettiCycleClass 1 (I c).stack (I c).isDM proper π hc coeff (x c))
            ((borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
              (borelCohomologyRingPullback (R := ℂ) (ev 0) (he 0) w)) := by
  intro B
  let : Module Λ B := Module.compHom B
    (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro basis value hp
  obtain ⟨b,R,hR,actS,ha,m,E,r₁,r₀,hE,hr,hv,fin,I,x,L,coeff,χ,hx,hL,hb,hχ,summand,hs,hc⟩ :=
    bigJFixed_partition_three Y basis value hp
  refine ⟨b,R,hR,actS,ha,m,E,r₁,r₀,hE,hr,hv,fin,I,x,L,coeff,χ,hx,hL,hb,hχ,?_⟩
  choose proper U π hπ he hh using hc
  let : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
  let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
  let _ := (torusReparametrizations_isFiltered hT).1
  let A := fun c => complexAlgebraicSpaceRealization.obj (U c)
  let : ∀ c, MulAction ℂˣ (A c) := fun c => Action.instMulAction (Action.trivial (V := Type) ℂˣ (A c))
  let : ∀ c, ContinuousSMul ℂˣ (A c) := fun c => trivialTorusAction_continuousSMul (A c)
  let p := (complexAlgebraicSpaceSchemeMap Y.over (𝟙 _)).hom
  let cmp := IsHomeomorph.homeomorph p (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y.over)
  let ev := fun c =>
    let mark := @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
      R.toOriginalOver (stableMapMarkedEvaluationOver Y T hT 3 0 (𝟙 T) 0)
    let f := (coarseModuliFactorOver (I c).isDM (π c) (hπ c)
      (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ (I c).component mark)).val
    cmp.symm.toContinuousMap.comp (complexAlgebraicSpaceRealization.map f).hom
  choose P hP hP' using fun c =>
    bigJFixed_component_pull (A c) (fun _ _ => rfl) (ev c) (he c 0)
      (localizedTrivialActionBettiCycleClass 1 (I c).stack (I c).isDM (proper c)
        (π c) (hπ c) coeff (x c))
  refine ⟨P, bigJFixed_three_contract basis P hP
    (fun idx => value false 3 0 idx 0 + value true 3 0 idx 0) ?_,
    fun c => ⟨proper c,U c,π c,hπ c,he c,hP' c⟩⟩
  intro idx
  refine (hs idx).trans (Finset.sum_congr rfl fun c _ => ?_)
  exact (hh c idx).trans (hP' c _).symm

end HodgeAtoms
