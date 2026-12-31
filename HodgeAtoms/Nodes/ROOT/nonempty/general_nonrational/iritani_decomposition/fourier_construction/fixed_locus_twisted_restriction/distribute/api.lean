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
public import TauCeti.Algebra.Polynomial.Laurent.TensorProduct

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.selected
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.inverse
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.labelled_term
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.distribution
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.selected
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.distribution
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_shapes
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

open Finset
open scoped Classical
open Opposite AlgebraicTopology.Singular TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
/-- The selected component sum at one stable arity and degree is the finite sum over its ordered shapes, for all insertions and powers simultaneously. -/
theorem bigJFixed_distribute :
    ∀ (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T').X Y.over := liftedTorusModObj Y.over
      ∀ (F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over) [IsClosedImmersion i.left],
        IsTorusFixedComponent Y F i →
      ∀ {N : ℕ} (b : Fin N → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
        (z : BorelCohomologyRing (ComplexPoint Y.over) ℂ),
        let Γ := effectiveNumericalCurveClasses Y.over.hom
        let Centre := effectiveNumericalCurveClasses F.over.hom
        ∀ (val : ∀ m : ℕ, Γ → (Fin m → Fin N) → (Fin (m+1) → ℕ) → LaurentPolynomial ℂ),
        IsBigJFixedSelected Y b F i z val →
        ∀ (m₀ : ℕ) (d₀ : Γ), (d₀ ≠ 0 ∨ 3 ≤ m₀+1) →
        ∃ (K : Finset (Σ s : ℕ, Centre × (Fin m₀ → Fin s) × (Fin s → Γ)))
          (part : (Σ s : ℕ, Centre × (Fin m₀ → Fin s) × (Fin s → Γ)) → (Fin m₀ → Fin N) → (Fin (m₀+1) → ℕ) → LaurentPolynomial ℂ),
          IsBigJFixedDistribution Y b F i z m₀ d₀ part ∧
          (∀ g, g ∉ K → ∀ w k, part g w k = 0) ∧
          ∀ w k, val m₀ d₀ w k = ∑ g ∈ K, part g w k := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  intro F₀ i₀ hi₀ hfix N basis z Γ Centre val hsel m₀ d hs
  let n := m₀ + 1
  let J := ↥(representedStableMapNumericalFiber Y d)
  let Shape := (Σ s : ℕ, Centre × (Fin m₀ → Fin s) × (Fin s → Γ))
  let Word := (Fin m₀ → Fin N) → (Fin n → ℕ) → LaurentPolynomial ℂ
  let Good := fun (j : J) (v' : Shape → Word) =>
    let β := j.val.2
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
        (coeff : Localization (equivariantChowDenominators.{0} 1) →+* LaurentPolynomial ℂ)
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
        ∃ summand : C → (Fin m₀ → Fin N) → (Fin n → ℕ) → LaurentPolynomial ℂ,
        let cap := fun c i => localizedEquivariantChernCap (F c)
          (stackFiniteLocallyFree_pullback (stackActionQuotientMap T' (F c).stack X.stack
            (F c).action X.action (I c).equivariant).left (L i)) 1
        ∃ keys : C → Finset (Σ s : ℕ, effectiveNumericalCurveClasses F₀.over.hom × (Fin m₀ → Fin s) × (Fin s → effectiveNumericalCurveClasses Y.over.hom)),
        (∀ g idx k, v' g idx k = ∑ c,
          if g ∈ keys c then ((keys c).card : ℂ)⁻¹ • summand c idx k else 0) ∧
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
        let selected := x c ≠ 0 ∧ IsNilpotent (cap c (Fin.last m₀)) ∧
          ∃ u q, Point.map i₀ q = ev (Fin.last m₀) u
        ((keys c).Nonempty ↔ selected) ∧
        (∀ g, g ∈ keys c ↔ selected ∧ ∃ x, IsBigJFixedShape Y F₀ i₀ (fam x) g) ∧
        ∀ idx k, summand c idx k =
          if ∃ u q, Point.map i₀ q = ev (Fin.last m₀) u then
          bigJFixed_componentScalar A
            (localizedTrivialActionBettiCycleClass 1 (I c).stack (I c).isDM proper π hc coeff
              (((List.ofFn fun i => cap c i ^ k i).reverse.prod) (x c)))
            ((List.ofFn fun l : Fin m₀ => pull l.castSucc (basis (idx l))).prod *
              pull (Fin.last m₀) z) else 0


  unfold IsBigJFixedSelected at hsel
  obtain ⟨h, hsum, hj⟩ := hsel m₀ d hs
  have each : ∀ j : J, ∃ (K : Finset Shape) (r : Shape → Word),
      Good j r ∧ (∀ g, g ∉ K → ∀ w k, r g w k = 0) ∧
      ∀ w k, h j w k = ∑ g ∈ K, r g w k := by
    intro j
    obtain ⟨b, R, hR, actS, ha, o, E, r₁, r₀, hE, hr, hv, fin, I, x, L, coeff, χ, hx, hL,
      hb, hχ, summand, hsu, htc⟩ := hj j
    let β := j.val.2
    let hT : IsSplitTorusOver T' := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    have geo := bigJFixed_component_shapes Y F₀ i₀ hfix m₀ β b R
    letI : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
    let X := stableMapEquivariantChowStack Y T' hT n β (𝟙 T')
    letI := (torusReparametrizations_isFiltered hT).1
    let C := ConnectedComponents (StackPoints R.stackOver.X)
    letI : Fintype C := fin
    let F := fun c => trivialEquivariantDMStack (I c).stack (I c).isDM 1
    let cap := fun c i => localizedEquivariantChernCap (F c)
      (stackFiniteLocallyFree_pullback (stackActionQuotientMap T' (F c).stack X.stack
        (F c).action X.action (I c).equivariant).left (L i)) 1
    have cases' : ∀ c : C, ∃ key : Finset Shape,
        (∀ w k, (if IsNilpotent (cap c (Fin.last m₀)) then summand c w k else 0) =
          if key.Nonempty then summand c w k else 0) ∧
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
        let selected := x c ≠ 0 ∧ IsNilpotent (cap c (Fin.last m₀)) ∧
          ∃ u q, Point.map i₀ q = ev (Fin.last m₀) u
        ((key).Nonempty ↔ selected) ∧
        (∀ g, g ∈ key ↔ selected ∧ ∃ x, IsBigJFixedShape Y F₀ i₀ (fam x) g) ∧
        ∀ idx k, summand c idx k =
          if ∃ u q, Point.map i₀ q = ev (Fin.last m₀) u then
          bigJFixed_componentScalar A
            (localizedTrivialActionBettiCycleClass 1 (I c).stack (I c).isDM proper π hc coeff
              (((List.ofFn fun i => cap c i ^ k i).reverse.prod) (x c)))
            ((List.ofFn fun l : Fin m₀ => pull l.castSucc (basis (idx l))).prod *
              pull (Fin.last m₀) z) else 0 := by
      intro c
      obtain ⟨proper, U, π, hc, he, hh⟩ := htc c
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
      let pt := Over.mk (𝟙 S)
      let q := (yonedaGrp.obj T').singleObjSection.toFunctor.obj (op pt)
      let fam := fun x : (I c).stack.val.obj ⟨op pt⟩ =>
          (show MarkedMapObject Y.over.hom (𝟙 S) n from
            (((I c).equivariant.app ⟨q⟩).toFunctor.obj x).obj)
      let selected := x c ≠ 0 ∧ IsNilpotent (cap c (Fin.last m₀)) ∧
          ∃ u q, Point.map i₀ q = ev (Fin.last m₀) u

      let shapes : Set Shape := {g | ∃ y, IsBigJFixedShape Y F₀ i₀ (fam y) g}
      by_cases h : selected
      · obtain ⟨hne,hfin⟩ := geo c (I c) (x c) h.1 (L (Fin.last m₀)) (hL _) h.2.1 U π hc h.2.2
        have hn : hfin.toFinset.Nonempty := by
          obtain ⟨g,hg⟩ := hne
          exact ⟨g,hfin.mem_toFinset.mpr hg⟩
        refine ⟨hfin.toFinset, ?_, proper,U,π,hc,he,?_⟩
        · intro w k
          rw [if_pos h.2.1, if_pos hn]
        · refine ⟨iff_of_true hn h, ?_, hh⟩
          intro g
          exact hfin.mem_toFinset.trans (and_iff_right h).symm
      · refine ⟨∅, ?_, proper,U,π,hc,he,?_⟩
        · intro w k
          rw [if_neg (Finset.not_nonempty_empty)]
          split_ifs with hnil
          · rw [hh w k]
            split_ifs with hit
            · have hx0 : x c = 0 := by
                by_contra hne
                exact h ⟨hne,hnil,hit⟩
              simp [hx0, bigJFixed_componentScalar]
            · rfl
          · rfl
        · refine ⟨iff_of_false Finset.not_nonempty_empty h, ?_, hh⟩
          intro g
          exact iff_of_false (notMem_empty _) (fun a => h a.1)
    choose keys hkeys using cases'
    let K := Finset.univ.biUnion keys
    let r : Shape → Word := fun g w k => ∑ c,
      if g ∈ keys c then ((keys c).card : ℂ)⁻¹ • summand c w k else 0
    refine ⟨K,r,?_,?_,?_⟩
    · exact ⟨b,R,hR,actS,ha,o,E,r₁,r₀,hE,hr,hv,fin,I,x,L,coeff,χ,hx,hL,hb,hχ,
        summand,keys,fun _ _ _ => rfl,fun c => (hkeys c).2⟩
    · intro g hg w k
      refine Finset.sum_eq_zero fun c _ => if_neg fun hm =>
        hg (mem_biUnion.mpr ⟨c,mem_univ _,hm⟩)
    · intro w k
      rw [hsu]
      unfold r
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [(hkeys c).1 w k]
      symm
      have sub : keys c ⊆ K := fun _ hg => mem_biUnion.mpr ⟨c,mem_univ _,hg⟩
      refine (Finset.sum_subset sub (fun g _ hg => if_neg hg)).symm.trans ?_
      trans ∑ _g ∈ keys c, ((keys c).card : ℂ)⁻¹ • summand c w k
      · exact Finset.sum_congr rfl fun g hg => if_pos hg
      rw [Finset.sum_const]
      by_cases hn : (keys c).Nonempty
      · have hn' : ((keys c).card : ℂ) ≠ 0 := by exact_mod_cast hn.card_pos.ne'
        rw [if_pos hn, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hn', one_smul]
      · rw [if_neg hn, not_nonempty_iff_eq_empty.mp hn, card_empty, zero_smul]
  choose K r hpart using each
  refine ⟨univ.biUnion K, fun g w k => ∑ j, r j g w k, ?_, ?_, ?_⟩
  · unfold IsBigJFixedDistribution
    exact ⟨r,fun _ _ _ => rfl, fun j => (hpart j).1⟩
  · intro g hg w k
    exact Finset.sum_eq_zero fun j _ => (hpart j).2.1 g
      (fun hg' => hg (mem_biUnion.mpr ⟨j,mem_univ _,hg'⟩)) w k
  · intro w k
    rw [hsum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hpart j).2.2 w k]
    exact Finset.sum_subset (fun _ hx => mem_biUnion.mpr ⟨j,mem_univ _,hx⟩)
      fun g _ hg => (hpart j).2.1 g hg w k

end HodgeAtoms
