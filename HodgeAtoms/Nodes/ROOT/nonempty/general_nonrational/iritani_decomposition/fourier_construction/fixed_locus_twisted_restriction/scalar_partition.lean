module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorZPos
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_j_function
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.laurent_coefficient_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lifted_torus_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.localized_laurent_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.equivariant_big_j_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restricts_to_twisted_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.center_normal_chern_class

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.negative_coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixedEulerJTerm_finite_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chow_moments
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normalized_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bigJFixedExpansionStages.stage_zero_api.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.jump_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.ample_energy_nonneg_finite
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restrict_coordinates
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.stage_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_correlator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_lower_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_output

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.word_evaluation
public section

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
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

open scoped TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers

open AlgebraicTopology.Singular TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans Classical
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
local notation "Laur" => LaurentPolynomial ℂ

/-- The stable marked correlators split into the two actual fixed-stack
integrals before choosing a target component or inserting the input. -/
theorem bigJFixed_scalar_partition :
    ∀ (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T').X Y.over := liftedTorusModObj Y.over
      ∀ {N : ℕ},
        let M := BorelCohomologyRing (ComplexPoint Y.over) ℂ
        letI : Module (Polynomial ℂ) M := Module.compHom M (Polynomial.aeval (R := ℂ)
          (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
        ∀ (b : Module.Basis (Fin N) (Polynomial ℂ) M) (δ : Fin N → ℕ),
        (∀ i k, k ≠ δ i → (b i) k = 0) →
        ∀ corr : ∀ m : ℕ, effectiveNumericalCurveClasses Y.over.hom →
            (Fin m → Fin N) → (Fin m → ℕ) → Polynomial ℂ,
        (∀ m d, (d ≠ 0 ∨ 3 ≤ m) → ∀ i k,
          IsGeometricBorelDescendantValue Y m d (fun l => b (i l)) k (corr m d i k)) →
        let Γ := effectiveNumericalCurveClasses Y.over.hom
        ∃ (C : Bool → ∀ m : ℕ, Γ → (Fin m → Fin N) → (Fin m → ℕ) → LaurentPolynomial ℂ),
          IsBigJFixedPartition Y b C ∧
          ∀ (m : ℕ) d, (d ≠ 0 ∨ 3 ≤ m+1) → ∀ i k,
            Polynomial.toLaurent (corr (m+1) d i k) =
              C false (m+1) d i k + C true (m+1) d i k := by
  classical
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  intro N M
  let : Module (Polynomial ℂ) M := Module.compHom M (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro b δ hb corr hcorr Γ
  have build : ∀ (m₀ : ℕ) (d : Γ), (d ≠ 0 ∨ 3 ≤ m₀ + 1) →
    let n := m₀ + 1
    ∀ j : representedStableMapNumericalFiber Y d,
    ∃ h : Bool → (Fin n → Fin N) → (Fin n → ℕ) → Laur,
      (∀ (idx : Fin n → Fin N) (k : Fin n → ℕ), ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      ∃ q : Polynomial ℂ, Polynomial.toLaurent q = LaurentPolynomial.T r * (h false idx k + h true idx k) ∧
      ∀ (deg : ℕ), ∃ N, ∀ s : ℕ, N ≤ s →
      ∀ A : FiniteBorelDescendantStage PUnit.{1} n s (2*s)
        (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit.{1} s),
      IsGeometricStableMapBorelStage Y n j.val.2 s A →
      (borelStageRestriction PUnit.{1} s (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ) q)) deg =
        (borelStageRestriction PUnit.{1} s
          (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ) (Polynomial.X ^ r)) *
          cohomologyInvTotal (finiteBorelDescendantCoefficient d (Finset.univ : Finset PUnit.{1})
          (fun _ => d) (fun _ => True) (by intro u; simp) (A.reindex Subtype.val)
          (fun l => borelStageRestriction (ComplexPoint Y.over) s (b (idx l))) k)) deg) ∧
      let β := j.val.2
      let hT : IsSplitTorusOver T' := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
      ∃ iso : {b : T' ⟶ T' // TauCeti.GroupScheme.IsIsogeny b},
      letI : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction iso.val.hom.hom Y.over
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
          (iso.val ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
            (Finsupp.single (ULift.up (0 : Fin 1)) (1 : ℤ))) =
            TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) χ ∧
          coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1))
            (equivariantChowCharacterGenerator (r := 1) χ)) = LaurentPolynomial.T 1 ∧
          ∃ summand : C → (Fin n → Fin N) → (Fin n → ℕ) → Laur,
          let cap := fun c i => localizedEquivariantChernCap (F c)
            (stackFiniteLocallyFree_pullback (stackActionQuotientMap T' (F c).stack X.stack
              (F c).action X.action (I c).equivariant).left (L i)) 1
          (∀ side idx k, h side idx k = ∑ c,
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
          let ev := fun i : Fin n =>
            let mark := @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
              R.toOriginalOver (stableMapMarkedEvaluationOver Y T' hT n β (𝟙 T') i)
            let f := (coarseModuliFactorOver (I c).isDM π hc
              (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ (I c).component mark)).val
            cmp.symm.toContinuousMap.comp (complexAlgebraicSpaceRealization.map f).hom
          ∃ he : ∀ i (t : ℂˣ) (u : A), ev i (t • u) = t • ev i u,
          ∀ idx k, summand c idx k =
            bigJFixed_componentScalar A
              (localizedTrivialActionBettiCycleClass 1 (I c).stack (I c).isDM proper π hc coeff
                (((List.ofFn fun i => cap c i ^ k i).reverse.prod) (x c)))
              ((List.ofFn fun i => (borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
                (borelCohomologyRingPullback (R := ℂ) (ev i) (he i) (b (idx i)))).prod) := by
    intro m₀ d hd n j
    let β := j.val.2
    let hT : IsSplitTorusOver T' := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    obtain ⟨v₀,w₀,hv₀,hstage,z,h⟩ := bigJFixed_represented_localization Y n d hd j
    have test := fun (idx : Fin n → Fin N) (k : Fin n → ℕ) =>
      bigJFixed_word_evaluation Y n d hd j rfl (fun i => b (idx i)) k v₀ w₀ hv₀ hstage z
    let : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction z.val.hom.hom Y.over
    let X := stableMapEquivariantChowStack Y T' hT n β (𝟙 T')
    let := (torusReparametrizations_isFiltered hT).1
    obtain ⟨R,hs,actS,ht,m,E,r₁,r₀,hn,hr,hv,w,heq,L,coeff,χ,hl,hb',hc,fin,I,x,e,y,hx,hy,hcap⟩ := h
    let C := ConnectedComponents (StackPoints R.stackOver.X)
    let : Fintype C := fin
    let F := fun c => trivialEquivariantDMStack (I c).stack (I c).isDM 1
    let cap := fun c i => localizedEquivariantChernCap (F c)
      (stackFiniteLocallyFree_pullback (stackActionQuotientMap T' (F c).stack X.stack
        (F c).action X.action (I c).equivariant).left (L i)) 1
    have realize : ∀ c : C,
      ∃ summand : (Fin n → Fin N) → (Fin n → ℕ) → Laur,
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
      ∀ idx k, summand idx k =
        bigJFixed_componentScalar A
          (localizedTrivialActionBettiCycleClass 1 (I c).stack (I c).isDM proper π hc coeff
            (((List.ofFn fun i => cap c i ^ k i).reverse.prod) (x c)))
          ((List.ofFn fun i => (borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
            (borelCohomologyRingPullback (R := ℂ) (ev i) (he i) (b (idx i)))).prod) := by
      intro c
      obtain ⟨proper,U,π,hU,hg⟩ := bigJFixed_coarse_fixed Y hT n β R.toOriginalOver (I c)
      let A := complexAlgebraicSpaceRealization.obj U
      let : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
      let : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
      let p := (complexAlgebraicSpaceSchemeMap Y.over (𝟙 _)).hom
      let cmp := IsHomeomorph.homeomorph p (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y.over)
      let ev := fun i : Fin n =>
        let mark := @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
          R.toOriginalOver (stableMapMarkedEvaluationOver Y T' hT n β (𝟙 T') i)
        let f := (coarseModuliFactorOver (I c).isDM π hU
          (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ (I c).component mark)).val
        cmp.symm.toContinuousMap.comp (complexAlgebraicSpaceRealization.map f).hom
      have he : ∀ i (t : ℂˣ) (u : A), ev i (t • u) = t • ev i u :=
        fun i t u => (bigJFixed_lift_torus Y.over z.val z.property (ev i u) (hg i u) t).symm
      refine ⟨fun idx k =>
        bigJFixed_componentScalar A
          (localizedTrivialActionBettiCycleClass 1 (I c).stack (I c).isDM proper π hU coeff
            (((List.ofFn fun i => cap c i ^ k i).reverse.prod) (x c)))
          ((List.ofFn fun i => (borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
            (borelCohomologyRingPullback (R := ℂ) (ev i) (he i) (b (idx i)))).prod), proper, U, π, hU, he, fun _ _ => rfl⟩
    choose summand hsum using realize
    let H := fun (side : Bool) (idx : Fin n → Fin N) (k : Fin n → ℕ) => ∑ c,
      if decide (IsNilpotent (cap c (Fin.last m₀))) = side then summand c idx k else 0
    refine ⟨H, ?_, z, R, hs, actS, ht, m, E, r₁, r₀, hn, hr, hv, fin, I, x, L, coeff,
      χ, hx, hl, hb', hc, summand, fun _ _ _ => rfl, hsum⟩
    intro idx k
    have split : H false idx k + H true idx k = ∑ c, summand c idx k := by
      unfold H
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      cases decide (IsNilpotent (cap c (Fin.last m₀))) <;> simp
    rw [split]
    refine test idx k R _ w (hv.trans hv₀.symm) heq L coeff χ hl hb' hc fin I x e y hy hcap
      (fun c => summand c idx k) ?_
    intro c
    obtain ⟨proper,U,π,hU,he,hs'⟩ := hsum c
    exact ⟨proper,U,π,hU,he,hs' idx k⟩
  choose h hh hp using build
  let C : Bool → ∀ n : ℕ, Γ → (Fin n → Fin N) → (Fin n → ℕ) → Laur :=
    fun side n => match n with
    | 0 => fun _ _ _ => 0
    | m+1 => fun d idx k => if hd : d ≠ 0 ∨ 3 ≤ m+1 then
        ∑ j, h m d hd j side idx k else 0
  refine ⟨C, (IsBigJFixedPartition_iff Y b C).mpr ?_, ?_⟩
  · intro m d n hd J
    exact ⟨h m d hd, fun _ _ _ => dite_eq_left hd, hp m d hd⟩
  intro m d hd idx k
  simp only [C, dite_eq_left hd, ← Finset.sum_add_distrib]
  exact bigJFixed_cleared_fiber_sum Y (m+1) d _ k _ (hcorr _ d hd idx k)
    (fun j => h m d hd j false idx k + h m d hd j true idx k) (fun j => hh m d hd j idx k)

end HodgeAtoms
