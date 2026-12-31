module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.distribution.api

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


public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_output
public import TauCeti.Algebra.Polynomial.Laurent.TensorProduct

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.selected
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.inverse
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.labelled_term
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.distribution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_keys
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.labelled_term.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.signed_cover_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.def.stack_layer.stable_map_object_property.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.free_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.leg.api
public noncomputable section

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

open scoped TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers

open Finset
open scoped Classical

open AlgebraicTopology.Singular Opposite TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
local notation "Laur" => LaurentPolynomial ℂ

/-- Localization components, numbered with their shape membership and fixed evaluations. -/
def bigJFixed_shapeComponents (Y : SmoothProjectiveComplexVariety)
    [ModObj (T').X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (F₀ : SmoothProjectiveComplexVariety) (i₀ : F₀.over ⟶ Y.over)
    {N : ℕ} (basis : Fin N → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
        (z : BorelCohomologyRing (ComplexPoint Y.over) ℂ)
        (m₀ : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
        {s₀ : ℕ} (e₀ : effectiveNumericalCurveClasses F₀.over.hom) (σ₀ : Fin m₀ → Fin s₀)
        (d₁ : Fin s₀ → effectiveNumericalCurveClasses Y.over.hom)
        (idx₀ : Fin m₀ → Fin N) (k₀ : Fin (m₀+1) → ℕ) (B : Type) (useC : B → Prop) (valC : B → Laur) : Prop :=
    let n := m₀ + 1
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
        ∃ summand : C → (Fin m₀ → Fin N) → (Fin n → ℕ) → Laur,
        let cap := fun c i => localizedEquivariantChernCap (F c)
          (stackFiniteLocallyFree_pullback (stackActionQuotientMap T' (F c).stack X.stack
            (F c).action X.action (I c).equivariant).left (L i)) 1
        ∃ keys : C → Finset (Σ s : ℕ, effectiveNumericalCurveClasses F₀.over.hom × (Fin m₀ → Fin s) × (Fin s → effectiveNumericalCurveClasses Y.over.hom)),
        ∃ eqv : B ≃ C,
          (∀ a, useC a ↔ ⟨s₀,e₀,σ₀,d₁⟩ ∈ keys (eqv a)) ∧
          (∀ a, valC a = summand (eqv a) idx₀ k₀) ∧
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

private theorem componentShare :
    ∀ (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T').X Y.over := liftedTorusModObj Y.over
      ∀ (F₀ : SmoothProjectiveComplexVariety) (i₀ : F₀.over ⟶ Y.over) [IsClosedImmersion i₀.left],
        IsTorusFixedComponent Y F₀ i₀ →
      ∀ {N : ℕ} (basis : Fin N → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
        (z : BorelCohomologyRing (ComplexPoint Y.over) ℂ)
        (m₀ : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
        {s₀ : ℕ} (e₀ : effectiveNumericalCurveClasses F₀.over.hom) (σ₀ : Fin m₀ → Fin s₀)
        (d₁ : Fin s₀ → effectiveNumericalCurveClasses Y.over.hom)
        (idx₀ : Fin m₀ → Fin N) (k₀ : Fin (m₀+1) → ℕ),
    let n := m₀ + 1
    ∀ h : (Σ s : ℕ, effectiveNumericalCurveClasses F₀.over.hom × (Fin m₀ → Fin s) ×
        (Fin s → effectiveNumericalCurveClasses Y.over.hom)) → (Fin m₀ → Fin N) → (Fin n → ℕ) → Laur,
    (let hT : IsSplitTorusOver T' := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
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
        ∃ summand : C → (Fin m₀ → Fin N) → (Fin n → ℕ) → Laur,
        let cap := fun c i => localizedEquivariantChernCap (F c)
          (stackFiniteLocallyFree_pullback (stackActionQuotientMap T' (F c).stack X.stack
            (F c).action X.action (I c).equivariant).left (L i)) 1
        ∃ keys : C → Finset (Σ s : ℕ, effectiveNumericalCurveClasses F₀.over.hom × (Fin m₀ → Fin s) × (Fin s → effectiveNumericalCurveClasses Y.over.hom)),
        (∀ g idx k, h g idx k = ∑ c,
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
              pull (Fin.last m₀) z) else 0) →
    let count := (univ.filter fun τ : Equiv.Perm (Fin s₀) =>
      τ ∘ σ₀ = σ₀ ∧ d₁ ∘ τ.symm = d₁).card
    ∃ (B : Type) (_ : Fintype B) (useC : B → Prop) (valC : B → Laur),
      bigJFixed_shapeComponents Y F₀ i₀ basis z m₀ β e₀ σ₀ d₁ idx₀ k₀ B useC valC ∧
      (∀ a, useC a → ∃ G : MarkedMapObject Y.over.hom (𝟙 S) (m₀+1),
        G.of.obj.IsStableMap ∧ markedMapDescendedDegreeOpen Y.structureMap (m₀+1) (Over.mk (𝟙 S)) G β = ⊤ ∧
        IsBigJFixedShape Y F₀ i₀ G ⟨s₀,e₀,σ₀,d₁⟩) ∧
      h ⟨s₀,e₀,σ₀,d₁⟩ idx₀ k₀ = (s₀.factorial : ℂ)⁻¹ •
        ∑ a, if useC a then (count : ℚ) • valC a else 0 := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  intro F₀ i₀ hi hfix N basis z m₀ β s₀ e₀ σ₀ d₁ idx₀ k₀ n h data count
  let hT : IsSplitTorusOver T' := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
  obtain ⟨b,hb⟩ := data
  have eval := bigJFixed_component_keys Y F₀ i₀ hfix m₀ β b
  let : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
  let := (torusReparametrizations_isFiltered hT).1
  obtain ⟨R,heq,actS,ha,m,E,r₁,r₀,hE,hr,hv,fin,I,x,L,coeff,χ,hx,hL,hχ,hcoeff,
    summand,keys,hsum,hc⟩ := hb
  let g := (⟨s₀,e₀,σ₀,d₁⟩ : Σ r : ℕ, effectiveNumericalCurveClasses F₀.over.hom ×
    (Fin m₀ → Fin r) × (Fin r → effectiveNumericalCurveClasses Y.over.hom))
  let E₀ := (Fintype.equivFin (ConnectedComponents (StackPoints R.stackOver.X))).symm
  refine ⟨Fin (Fintype.card (ConnectedComponents (StackPoints R.stackOver.X))), inferInstance, fun a => g ∈ keys (E₀ a), fun a => summand (E₀ a) idx₀ k₀, ?_, ?_, ?_⟩
  · exact ⟨b,R,heq,actS,ha,m,E,r₁,r₀,hE,hr,hv,fin,I,x,L,coeff,χ,hx,hL,hχ,hcoeff,
      summand,keys,E₀,fun _ => Iff.rfl,fun _ => rfl,hc⟩
  · intro a ha
    obtain ⟨_,_,_,_,_,_,hk,_⟩ := hc (E₀ a)
    obtain ⟨_,y,hy⟩ := (hk g).mp ha
    let pt := Over.mk (𝟙 S)
    let q := (yonedaGrp.obj T').singleObjSection.toFunctor.obj (op pt)
    have hp := (((I (E₀ a)).equivariant.app ⟨q⟩).toFunctor.obj y).property
    exact ⟨_, stableMapObjectProperty_prop_iff.mp (degreeStableMapProperty_stable hp),
      degreeStableMapProperty_degree hp, hy⟩
  rw [hsum, Finset.smul_sum]
  symm
  refine Fintype.sum_equiv E₀ _ _ fun a => ?_
  by_cases hg : g ∈ keys (E₀ a)
  · rw [ite_eq_left hg, ite_eq_left hg]
    obtain ⟨proper,U,π,hπ,he,hsel,hkeys,hs⟩ := hc (E₀ a)
    have sel := hsel.mp ⟨_,hg⟩
    have hk := (eval R (E₀ a) (I (E₀ a)) (x (E₀ a)) sel.1 (L (Fin.last m₀)) (hL _)
      sel.2.1 (keys (E₀ a)) (fun g => (hkeys g).trans (and_iff_right sel)) e₀ σ₀ d₁ hg).2.2 g hg
    have heq : (keys (E₀ a)).card * count = s₀.factorial := by
      simpa only [g, count, Sigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq] using hk
    have hn : (count : ℂ) ≠ 0 := by
      have h0 : count ≠ 0 := fun z => Nat.factorial_ne_zero s₀ (by rw [← heq,z,mul_zero])
      exact_mod_cast h0
    rw [← heq, Nat.cast_mul, mul_inv, Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℂ count,
      ← mul_smul, mul_assoc, inv_mul_cancel₀ hn, mul_one]
  · rw [ite_eq_right hg, ite_eq_right hg, smul_zero]

private theorem bigJFixed_shape_fibre {Γ Centre : Type} {m₀ s : ℕ}
    (e : Centre) (σ : Fin m₀ → Fin s) (d : Fin s → Γ)
    (term : (Σ r : ℕ, Centre × (Fin r → ℕ) × (Fin m₀ → Fin r) × (Fin r → Γ)) → Laur)
    (L : Finset (Σ r : ℕ, Centre × (Fin r → ℕ) × (Fin m₀ → Fin r) × (Fin r → Γ)))
    (hL : ∀ gr, gr ∉ L → term gr = 0) :
    let erase := fun g : (Σ r : ℕ, Centre × (Fin r → ℕ) × (Fin m₀ → Fin r) × (Fin r → Γ)) =>
      (⟨g.1, g.2.1, g.2.2.2⟩ : (Σ r : ℕ, Centre × (Fin m₀ → Fin r) × (Fin r → Γ)))
    (∑ᶠ t : Fin s → ℕ, term ⟨s,e,t,σ,d⟩) =
      ∑ gr ∈ L, if erase gr = ⟨s,e,σ,d⟩ then term gr else 0 := by
  intro erase
  let put := fun t : Fin s → ℕ =>
    (⟨s,e,t,σ,d⟩ : Σ r : ℕ, Centre × (Fin r → ℕ) × (Fin m₀ → Fin r) × (Fin r → Γ))
  have inj : Function.Injective put := by
    intro t u hu
    simpa [put] using hu
  let J := L.filter fun gr => erase gr = ⟨s,e,σ,d⟩
  rw [← Finset.sum_filter]
  refine (finsum_eq_sum_of_support_subset (fun t => term (put t))
    (s := J.preimage put inj.injOn) ?_).trans (Finset.sum_preimage put J inj.injOn term ?_)
  · intro t ht
    exact Finset.mem_preimage.mpr (Finset.mem_filter.mpr
      ⟨Classical.byContradiction fun h => ht (hL (put t) h),rfl⟩)
  · rintro ⟨r,e',t,σ',d'⟩ hg h
    have eq := (Finset.mem_filter.mp hg).2
    change (⟨r,e',σ',d'⟩ : Σ r : ℕ, Centre × (Fin m₀ → Fin r) × (Fin r → Γ)) = _ at eq
    cases eq
    exact (h ⟨t,rfl⟩).elim


/-- Ordered contraction identity for stable occupied arms in a fixed numerical shape. -/
def bigJFixed_shapeStable : Prop :=
    ∀ (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T').X Y.over := liftedTorusModObj Y.over
      ∀ (F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over) [IsClosedImmersion i.left],
        IsTorusFixedComponent Y F i →
      ∀ {Wt : Finset ℤ} (hw : 0 ∉ Wt) (V : Wt → FiniteLocallyFreeSheaf F.scheme),
        IsNormalWeightDecomposition Y F i Wt V →
      ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (φ : Module.Basis ν ℂ (CohomologyRing F))
        (deg : ν → ℕ), (∀ j, φ j ∈ DirectSum.summand ℂ (cohomologyPart F) (deg j)) →
        letI : MulAction ℂˣ (ComplexPoint F.over) :=
          Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
        letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
          trivialTorusAction_continuousSMul (ComplexPoint F.over)
        let _H := CohomologyRing F
        ∀ (heq : ∀ (t : ℂˣ) (q : ComplexPoint F.over),
            Point.continuousMap i (t • q) = t • Point.continuousMap i q)
          {N : ℕ},
        let M := BorelCohomologyRing (ComplexPoint Y.over) ℂ
        letI : Module (Polynomial ℂ) M := Module.compHom M (Polynomial.aeval (R := ℂ)
          (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
        ∀ (b : Module.Basis (Fin N) (Polynomial ℂ) M) (δ : Fin N → ℕ) (bd : Fin N → M),
        (∀ i k, k ≠ δ i → (b i) k = 0) →
        (∀ i j, IsGeometricBorelDescendantValue Y 3 0 ![b j, bd i, 1] (fun _ => 0)
          (if i = j then 1 else 0)) →
        let Γ := effectiveNumericalCurveClasses Y.over.hom
        ∀ (D : ∀ m : ℕ, Γ → (Fin (m+1) → Fin N) → (Fin m → ℕ) → ℤ → LaurentPolynomial ℂ), IsBigJFixedInverse Y b D →
        let E := borelTrivialActionPolynomialEquiv (ComplexPoint F.over) (fun _ _ => rfl)
        let emb := numericalInclusionPushforward (Z := F) (Y := Y) i.left (Over.w i)
        ∀ j : ℕ,
        let res := fun x : M => E.symm (borelCohomologyRingPullback (R := ℂ)
          (Point.continuousMap i) heq x)
        ∀ (p : ℕ), p < 2 → ∀ c : Fin N → Polynomial ℂ,
          (∀ l, δ l % 2 ≠ p → c l = 0) →
        ∀ (m₀ : ℕ) (d₀ : Γ), (d₀ ≠ 0 ∨ 3 ≤ m₀+1) →
        let Centre := effectiveNumericalCurveClasses F.over.hom
        let coord := fun (x : M) (r : ν) => TensorProduct.rid ℂ (LaurentPolynomial ℂ)
          ((φ.coord r).lTensor (LaurentPolynomial ℂ)
            (TauCeti.toLaurentTensor ℂ (CohomologyRing F) (res x)))
          ∀ (s : ℕ) (e : Centre) (σ : Fin m₀ → Fin s) (d : Fin s → Γ)
            (w : Fin m₀ → Fin N) (k : Fin m₀ → ℕ),
          let I := ↥(representedStableMapNumericalFiber Y d₀)
          ∀ (C : I → Type) [∀ a, Fintype (C a)] (selected : ∀ a, C a → Prop)
            (fixed : ∀ a, C a → Laur),
          (∀ a, bigJFixed_shapeComponents Y F i b (∑ l, c l • b l) m₀ a.val.2 e σ d w
            (Fin.snoc (α := fun _ => ℕ) k j) (C a) (selected a) (fixed a)) →
          let good := (e ≠ 0 ∨ 3 ≤ s + 1) ∧ (show Γ from emb e) + ∑ i, d i = d₀

          good → ∀ {q : ℕ} (u : Fin q ↪ Fin s),
          (∀ i, i ∉ Set.range u ↔ (univ.filter fun a => σ a = i).card = 1 ∧ d i = 0) →
          let last := coord (∑ l, c l • b l)
    let slots := fun i => Finset.univ.filter fun a => σ a = i
    let _ord := fun i => (slots i).orderEmbOfFin rfl
    ∀ _stable : ∀ l, d (u l) ≠ 0 ∨ 3 ≤ (slots (u l)).card + 1,

    let count := (univ.filter fun τ : Equiv.Perm (Fin s) =>
      τ ∘ σ = σ ∧ d ∘ τ.symm = d).card
    (∑ a, ∑ c, if selected a c then (count : ℚ) • fixed a c else 0) =
      ∑ᶠ t, bigJFixed_rawContraction (Γ := ↥Γ) (Centre := ↥Centre) (ν := ν) (N := N)
        emb δ (fun l => coord (b l)) (fun l => coord (bd l)) last D
        (fun s d u => eulerNormalizationTwistedCorrelator F hw V s d (fun i => φ (u i)))
        m₀ d₀ j w k s e t σ d
section
variable (hInputs : bigJFixed_shapeStable)
include hInputs in
/-- Stable occupied shapes suffice for the distribution identity. An empty arm of
degree zero forces both sides to vanish. -/
theorem bigJFixed_one_shape_of_stable :
    ∀ (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T').X Y.over := liftedTorusModObj Y.over
      ∀ (F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over) [IsClosedImmersion i.left],
        IsTorusFixedComponent Y F i →
      ∀ {Wt : Finset ℤ} (hw : 0 ∉ Wt) (V : Wt → FiniteLocallyFreeSheaf F.scheme),
        IsNormalWeightDecomposition Y F i Wt V →
      ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (φ : Module.Basis ν ℂ (CohomologyRing F))
        (deg : ν → ℕ), (∀ j, φ j ∈ DirectSum.summand ℂ (cohomologyPart F) (deg j)) →
        letI : MulAction ℂˣ (ComplexPoint F.over) :=
          Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
        letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
          trivialTorusAction_continuousSMul (ComplexPoint F.over)
        let _H := CohomologyRing F
        ∀ (heq : ∀ (t : ℂˣ) (q : ComplexPoint F.over),
            Point.continuousMap i (t • q) = t • Point.continuousMap i q)
          {N : ℕ},
        let M := BorelCohomologyRing (ComplexPoint Y.over) ℂ
        letI : Module (Polynomial ℂ) M := Module.compHom M (Polynomial.aeval (R := ℂ)
          (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
        ∀ (b : Module.Basis (Fin N) (Polynomial ℂ) M) (δ : Fin N → ℕ) (bd : Fin N → M),
        (∀ i k, k ≠ δ i → (b i) k = 0) →
        (∀ i j, IsGeometricBorelDescendantValue Y 3 0 ![b j, bd i, 1] (fun _ => 0)
          (if i = j then 1 else 0)) →
        let Γ := effectiveNumericalCurveClasses Y.over.hom
        ∀ (D : ∀ m : ℕ, Γ → (Fin (m+1) → Fin N) → (Fin m → ℕ) → ℤ → LaurentPolynomial ℂ), IsBigJFixedInverse Y b D →
        let E := borelTrivialActionPolynomialEquiv (ComplexPoint F.over) (fun _ _ => rfl)
        let emb := numericalInclusionPushforward (Z := F) (Y := Y) i.left (Over.w i)
        ∀ j : ℕ,
        let res := fun x : M => E.symm (borelCohomologyRingPullback (R := ℂ)
          (Point.continuousMap i) heq x)
        ∀ (p : ℕ), p < 2 → ∀ c : Fin N → Polynomial ℂ,
          (∀ l, δ l % 2 ≠ p → c l = 0) →
        ∀ (m₀ : ℕ) (d₀ : Γ), (d₀ ≠ 0 ∨ 3 ≤ m₀+1) →
        let Centre := effectiveNumericalCurveClasses F.over.hom
        ∀ part : (Σ s : ℕ, Centre × (Fin m₀ → Fin s) × (Fin s → Γ)) → (Fin m₀ → Fin N) → (Fin (m₀+1) → ℕ) → LaurentPolynomial ℂ,
        IsBigJFixedDistribution Y b F i (∑ l, c l • b l) m₀ d₀ part →
        let coord := fun (x : M) (r : ν) => TensorProduct.rid ℂ (LaurentPolynomial ℂ)
          ((φ.coord r).lTensor (LaurentPolynomial ℂ)
            (TauCeti.toLaurentTensor ℂ (CohomologyRing F) (res x)))
        let summand := bigJFixed_labelledTerm (Γ := ↥Γ) (Centre := ↥Centre) (ν := ν) (N := N) emb δ
          (fun l => coord (b l)) (fun l => coord (bd l)) (coord (∑ l, c l • b l)) D
          (fun s d u => eulerNormalizationTwistedCorrelator F hw V s d (fun i => φ (u i)))
          m₀ d₀ j
        let erase := fun g : (Σ s : ℕ, Centre × (Fin s → ℕ) × (Fin m₀ → Fin s) × (Fin s → Γ)) =>
          (⟨g.1, g.2.1, g.2.2.2⟩ : (Σ s : ℕ, Centre × (Fin m₀ → Fin s) × (Fin s → Γ)))
        ∀ L : Finset (Σ s : ℕ, Centre × (Fin s → ℕ) × (Fin m₀ → Fin s) × (Fin s → Γ)),
          (∀ w k graph, graph ∉ L → summand w k graph = 0) →
          ∀ g w k, part g w (Fin.snoc (α := fun _ => ℕ) k j) =
            ∑ gr ∈ L, if erase gr = g then summand w k gr else 0 := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  refine fun F i _ hfix {Wt} hw V hv {ν} _ _ φ deg hdeg => ?_
  let : MulAction ℂˣ (ComplexPoint F.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  let : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint F.over)
  intro H heq N M
  let : Module (Polynomial ℂ) M := Module.compHom M
    (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro b δ bd hb hbd Γ D hinv E emb j res p hp c hcp m₀ d₀ hstable Centre part hpart
    coord summand erase L hL
  rintro ⟨s,e,σ,d⟩ w k
  let g := (⟨s,e,σ,d⟩ : Σ r : ℕ, Centre × (Fin m₀ → Fin r) × (Fin r → Γ))
  obtain ⟨h, hsum, hj⟩ := (IsBigJFixedDistribution_iff Y b F i _ m₀ d₀ part).mp hpart
  have shares := fun a : ↥(representedStableMapNumericalFiber Y d₀) =>
    componentShare Y F i hfix b (∑ l, c l • b l) m₀ a.val.2 e σ d w
      (Fin.snoc (α := fun _ => ℕ) k j) (h a) (hj a)
  choose C fin selected fixed pres using shares
  let : ∀ a, Fintype (C a) := fin
  unfold bigJFixed_shapeStable at hInputs
  have inputs := hInputs Y F i hfix hw V hv φ deg hdeg heq b δ bd hb hbd
    D hinv j p hp c hcp m₀ d₀ hstable s e σ d w k C selected fixed (fun a => (pres a).1)
  let count := (univ.filter fun τ : Equiv.Perm (Fin s) =>
    τ ∘ σ = σ ∧ d ∘ τ.symm = d).card
  let raw := fun t : Fin s → ℕ => bigJFixed_rawContraction (Γ := ↥Γ) (Centre := ↥Centre)
    (ν := ν) (N := N) emb δ (fun l => coord (b l)) (fun l => coord (bd l))
    (coord (∑ l, c l • b l)) D
    (fun s d u => eulerNormalizationTwistedCorrelator F hw V s d (fun i => φ (u i)))
    m₀ d₀ j w k s e t σ d
  have eq : (∑ a, ∑ c, if selected a c then (count : ℚ) • fixed a c else 0) = ∑ᶠ t, raw t := by
    by_cases hd : (e ≠ 0 ∨ 3 ≤ s + 1) ∧ (show Γ from emb e) + ∑ i, d i = d₀

    · obtain ⟨n,u,free⟩ := bigJFixed_free_iff σ d
      let slots := fun i => univ.filter fun a => σ a = i
      by_cases stable : ∀ l, d (u l) ≠ 0 ∨ 3 ≤ (slots (u l)).card + 1
      · exact inputs hd u free stable
      push Not at stable
      obtain ⟨l,hl,hn⟩ := stable
      have hs : (slots (u l)).card = 0 := by
        have ne : (slots (u l)).card ≠ 1 := fun h =>
          (free (u l)).mpr ⟨h,hl⟩ ⟨l,rfl⟩
        omega
      have hz (t) : raw t = 0 := by
        unfold raw
        rw [bigJFixed_rawContraction_expansion]
        refine (ite_eq_left hd).trans ?_
        apply smul_eq_zero_of_right
        apply Finset.sum_eq_zero
        intro v _
        rw [show (∏ i, bigJFixed_leg δ (fun j => coord (b j)) (fun j => coord (bd j)) D
            (slots i).card (d i) (fun a => k ((slots i).orderEmbOfFin rfl a)) (t i)
            (fun a => w ((slots i).orderEmbOfFin rfl a)) (v i.castSucc)) = 0 from
          Finset.prod_eq_zero (mem_univ (u l)) (by
            rw [bigJFixed_leg_def, dite_eq_right (by omega), ite_eq_left ⟨hs,hl⟩]), zero_mul, zero_mul]
      rw [show raw = (fun _ => 0) from funext hz, finsum_zero]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun r _ => ite_eq_right ?_
      intro hr
      obtain ⟨G,_,_,hsh⟩ := (pres a).2.1 r hr
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hZ⟩ := (IsBigJFixedShape_iff Y F i G _).mp hsh
      have h := hZ (u l)
      dsimp only at h
      rw [dite_eq_right (by change ¬ ((slots (u l)).card = 1 ∧ _); omega)] at h
      obtain ⟨B,_,hB,⟨β,hβ,ht⟩,_⟩ := h
      exact (not_le.mpr hn) (bigJFixed_branch_degree Y _ B hB _ β hβ ht hl)
    · have hz (t) : raw t = 0 := by
        unfold raw
        rw [bigJFixed_rawContraction_expansion]
        exact ite_eq_right hd
      rw [show raw = (fun _ => 0) from funext hz, finsum_zero]
      exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun r _ => ite_eq_right (by
        intro hr
        obtain ⟨G,hs,hg,hsh⟩ := (pres a).2.1 r hr
        have hm := (mem_representedStableMapNumericalFiber Y d₀ _).mp a.property
        have hmem : a.val.2 ∈ representedStableMapHomologyClasses Y.over d₀ := by
          exact (congrArg (representedStableMapHomologyClasses Y.over) hm.2).le hm.1
        exact hd (bigJFixed_shape_degree Y F i G e σ d hsh hs d₀ ⟨_,hmem,hg⟩))
  rw [hsum, Finset.sum_congr rfl (fun a _ => (pres a).2.2), ← Finset.smul_sum, eq, smul_finsum]
  refine Eq.trans ?_ ((bigJFixed_shape_fibre e σ d (summand w k) L (hL w k)).trans ?_)
  · exact finsum_congr fun t => bigJFixed_rawContraction_factorial (Γ := ↥Γ) (Centre := ↥Centre)
      emb δ (fun l => coord (b l)) (fun l => coord (bd l)) (coord (∑ l, c l • b l)) D
      (fun s d u => eulerNormalizationTwistedCorrelator F hw V s d (fun i => φ (u i)))
      m₀ d₀ j w k s e t σ d
  · exact Finset.sum_congr rfl fun gr _ => by dsimp only [erase]; split_ifs <;> rfl

end
end HodgeAtoms
