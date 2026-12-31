module

public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler
public import HodgeAtoms.Nodes.Concepts.moving_dual_obstruction_complex
public import HodgeAtoms.Nodes.Concepts.moving_weight_euler_cap
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.weightSubbundleComplex
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors
public import HodgeAtoms.Nodes.«def».chow.localized_two_term_euler_action
import HodgeAtoms.Nodes.«def».chow.localized_two_term_euler_action.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.assembly.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.assembly
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_presentation_helpers.finite_weights
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_presentation_helpers.connected_realization
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "GTor" k:max r:max => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "WTor" k:max r:max => splitTorusOver (Spec (CommRingCat.of k)) (ULift (Fin r))

section GeneralPresentationProjector

variable {S : Scheme.{u}} {r : ℕ} {F : FppfSliceStack S}
  (hF : IsDeligneMumford (OnBase F).X)
  {E : DerivedCategory (DifferentialStackModules (OnBase F).X)} {desc : _}
  (V : EquivariantVectorBundlePresentation (hDerivedProd := smallEtaleHasDerivedCategory _)
    (hDerivedTriple := smallEtaleHasDerivedCategory _) hF
    (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) F)
    (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (OnBase F) hF)
    (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (OnBase F) hF) E desc)

/-- The trivial-character projector on a term of an equivariant bundle presentation. -/
def presentationProjector (l : ℤ) : V.complex.X l ⟶ V.complex.X l :=
  moduleWeightProjector r F hF (V.complex.X l) (V.quasicoherent l) (V.lin l) 1

/-- The named presentation projector is the trivial-character projector at its degree. -/
theorem presentationProjector_eq (l : ℤ) :
    presentationProjector hF V l =
      moduleWeightProjector r F hF (V.complex.X l) (V.quasicoherent l) (V.lin l) 1 :=
  rfl

/-- The obstruction differential commutes with the trivial-character projectors. -/
theorem presentationProjector_comm :
    V.complex.d (-1) 0 ≫ presentationProjector hF V 0 =
      presentationProjector hF V (-1) ≫ V.complex.d (-1) 0 := by
  rw [presentationProjector_eq hF V 0, presentationProjector_eq hF V (-1)]
  exact (splitTorus_moduleWeightProjectors r F hF).2.2.1
    (V.quasicoherent (-1)) (V.quasicoherent 0) (V.lin (-1)) (V.lin 0)
    (V.complex.d (-1) 0) (V.diff_equivariant (-1)) 1

end GeneralPresentationProjector

variable {k : Type u} [Field k] {r : ℕ} {F : FppfSliceStack (Spec (CommRingCat.of k))}
  (hF : IsSeparatedDMFiniteType (OnBase F))
  {E : DerivedCategory (DifferentialStackModules (OnBase F).X)} {desc : _}
  (V : EquivariantVectorBundlePresentation (hDerivedProd := smallEtaleHasDerivedCategory _)
    (hDerivedTriple := smallEtaleHasDerivedCategory _) hF.1
    (trivialDmStackGroupAction (WTor k r) F)
    (groupSchemeActionProduct_isDeligneMumford (WTor k r) (OnBase F) hF.1)
    (groupSchemeActionTriple_isDeligneMumford (WTor k r) (OnBase F) hF.1) E desc)

/-- The weight subsheaves of a term of an equivariant bundle presentation. -/
@[no_expose] def presentationWeightTerm (l : ℤ) (χ : Fin r →₀ ℤ) : DifferentialStackModules (OnBase F).X :=
  (V.weightSubbundleComplex (Multiplicative.ofAdd χ)).X l

/-- Take the dual of the moving part of a two-term obstruction complex. -/
@[no_expose] def stackMovingDualOf {X : StackInGroupoids.{u}}
    (K : CochainComplex (DifferentialStackModules X) ℤ)
    (eN : K.X (-1) ⟶ K.X (-1)) (eZ : K.X 0 ⟶ K.X 0)
    (h : K.d (-1) 0 ≫ eZ = eN ≫ K.d (-1) 0) :
    CochainComplex (DifferentialStackModules X) ℤ :=
  movingDualObstructionComplex.{u + 1} (structureSheafCommRing X.toSchPseudofunctor)
    (K.d (-1) 0) eN eZ h

/-- The moving virtual normal complex `[N⁰ → N¹]` in degrees `0` and `1`: the duals of the moving
subsheaves of the terms of degrees `0` and `-1`, with the dual differential. -/
@[no_expose] def movingVirtualNormalComplex :
    CochainComplex (DifferentialStackModules (OnBase F).X) ℤ :=
    stackMovingDualOf V.complex
      (presentationProjector hF.1 V (-1))
      (presentationProjector hF.1 V 0)
      (presentationProjector_comm hF.1 V)

/-- On a connected stack the duals of the nontrivial weight subsheaves of an equivariant bundle
are presented by finitely many ordinary bundles of constant rank. -/
theorem movingWeightBundlePresentation_exists
    [ConnectedSpace (StackPoints (OnBase F).X)] (l : ℤ) :
    Nonempty (MovingWeightBundlePresentation r F hF.1
      (V.complex.X l) (V.quasicoherent l) (V.lin l)) := by
  classical
  obtain ⟨S, hS⟩ := exists_finset_isZero_moduleWeightSubsheaf hF
    (V.complex.X l) (V.locallyFree l) (V.quasicoherent l) (V.lin l)
  let chars : List (Fin r →₀ ℤ) := (S.erase 0).toList
  have hdistinct : chars.Nodup := Finset.nodup_toList _
  have hmoving : (0 : Fin r →₀ ℤ) ∉ chars := by
    intro h
    have hmem : (0 : Fin r →₀ ℤ) ∈ S.erase 0 := Finset.mem_toList.mp h
    exact (Finset.mem_erase.mp hmem).1 rfl
  have hcomplete : ∀ χ : Fin r →₀ ℤ, χ ≠ 0 → χ ∉ chars →
      Limits.IsZero (moduleWeightSubsheaf r F hF.1 (V.complex.X l)
        (V.quasicoherent l) (V.lin l) (Multiplicative.ofAdd χ)) := by
    intro χ hne hnot
    apply hS χ
    intro hSmem
    exact hnot (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hne, hSmem⟩))
  let N : {χ // χ ∈ chars} → DifferentialStackModules (OnBase F).X := fun χ =>
    moduleWeightSubsheaf r F hF.1 (V.complex.X l) (V.quasicoherent l) (V.lin l)
      (Multiplicative.ofAdd χ.val)
  have hExists : ∀ χ : {χ // χ ∈ chars},
      ∃ (E : StackFiniteLocallyFreeModule (OnBase F).X) (ρ : ℕ),
        (∀ (x : (OnBase F).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
          (E.pullback x).rank t = ρ) ∧
        Nonempty ((SheafOfModules.restrictScalars
          (structureSheafComparison (OnBase F).X).hom).obj
            (stackFiniteLocallyFree_toEtale E) ≅ (N χ).dual) := by
    intro χ
    let Nχ := N χ
    have hNχ_lf : SheafOfModules.isFiniteLocallyFree
        (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing (OnBase F).X.toSchPseudofunctor)) Nχ :=
      ((splitTorus_moduleWeightProjectors r F hF.1).2.2.2.2.2.1
        (V.complex.X l) (V.locallyFree l) (V.quasicoherent l) (V.lin l)).1 χ.val
    haveI := HodgeAtoms.Stack.etaleSite_hasPullbacks (OnBase F).X.toSchPseudofunctor
    haveI : Nχ.IsLocallyFree := hNχ_lf.1
    haveI : Nχ.IsFinitePresentation := hNχ_lf.2
    haveI : ∀ A : AlgebraicSpaceEtaleObject (OnBase F).X.toSchPseudofunctor,
        HasSheafify ((etaleTopology (OnBase F).X.toSchPseudofunctor).over A)
          AddCommGrpCat.{u + 1} := fun A => by infer_instance
    haveI : ∀ A : AlgebraicSpaceEtaleObject (OnBase F).X.toSchPseudofunctor,
        ((etaleTopology (OnBase F).X.toSchPseudofunctor).over A).WEqualsLocallyBijective
          AddCommGrpCat.{u + 1} := fun A => by infer_instance
    haveI : ∀ (A : AlgebraicSpaceEtaleObject (OnBase F).X.toSchPseudofunctor) (W : Over A),
        HasSheafify (((etaleTopology (OnBase F).X.toSchPseudofunctor).over A).over W)
          AddCommGrpCat.{u + 1} :=
      fun A W => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
    haveI : ∀ (A : AlgebraicSpaceEtaleObject (OnBase F).X.toSchPseudofunctor) (W : Over A),
        (((etaleTopology (OnBase F).X.toSchPseudofunctor).over A).over W).WEqualsLocallyBijective
          AddCommGrpCat.{u + 1} := fun A W => by infer_instance
    have hDual_lf : SheafOfModules.isFiniteLocallyFree
        (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing (OnBase F).X.toSchPseudofunctor)) Nχ.dual :=
      SheafOfModules.isFiniteLocallyFree_ihom_unit Nχ
    exact exists_stackFiniteLocallyFreeModule_etaleIso_and_rank hF.1 Nχ.dual hDual_lf
  choose bundle rank hRank hReal using hExists
  refine ⟨{
    characters := chars
    distinct := hdistinct
    moving := hmoving
    complete := hcomplete
    bundle := bundle
    realization := fun χ => Classical.choice (hReal χ)
    rank := rank
    hasRank := fun χ x t => hRank χ x t
  }⟩

/-- Cap by the Euler class of `[N⁰ → N¹]` on character-localized equivariant Chow homology:
the top Chern cap of `N⁰` composed with the inverse of the top Chern cap of `N¹`. -/
@[no_expose] def movingVirtualEulerCap
    (N₀ : MovingWeightBundlePresentation r F hF.1
      (V.complex.X 0) (V.quasicoherent 0) (V.lin 0))
    (N₁ : MovingWeightBundlePresentation r F hF.1
      (V.complex.X (-1)) (V.quasicoherent (-1)) (V.lin (-1)))
    {projectionDesc : _} (hProjection : IsTorsorQuotientCoconeEvaluation (𝟙 (GTor k r)) F F
      (trivialCoherentAction (yonedaGrp.obj (GTor k r)) F.val) (𝟙 _) projectionDesc) :
    (Module.End (Localization (equivariantChowDenominators.{u} r))
      (LocalizedEquivariantChow (trivialEquivariantDMStack F hF r)))ˣ :=
  localizedTwoTermEulerAction (trivialEquivariantDMStack F hF r)
    (movingBundleOnTrivialQuotient F hF N₀ hProjection)
    (movingBundleOnTrivialQuotient F hF N₁ hProjection)
    _ _ (movingBundleOnTrivialQuotient_rank F hF N₀ hProjection)
    (movingBundleOnTrivialQuotient_rank F hF N₁ hProjection)
    (movingBundle_topChernCap_isUnit F hF N₀ hProjection)
    (movingBundle_topChernCap_isUnit F hF N₁ hProjection)

/-- The top Chern cap of the moving bundle at the rank sum is the moving Euler cap of the
presentation, computed with the quotient projection. -/
theorem movingBundle_topChernCap_eq_movingWeightEulerCap
    (l : ℤ)
    (N : MovingWeightBundlePresentation r F hF.1
      (V.complex.X l) (V.quasicoherent l) (V.lin l))
    {projectionDesc : _} (hProjection : IsTorsorQuotientCoconeEvaluation (𝟙 (GTor k r)) F F
      (trivialCoherentAction (yonedaGrp.obj (GTor k r)) F.val) (𝟙 _) projectionDesc) :
    localizedEquivariantChernCap (trivialEquivariantDMStack F hF r)
        (movingBundleOnTrivialQuotient F hF N hProjection)
        ((N.characters.attach.map N.rank).sum) =
      movingWeightEulerCap (trivialEquivariantDMStack F hF r)
        (trivialActionQuotientProjection (GTor k r) F projectionDesc hProjection).left
        N.characters N.bundle N.rank N.hasRank := by
  let X : AffineEquivariantDMStack k r := trivialEquivariantDMStack F hF r
  let p := (trivialActionQuotientProjection (GTor k r) F projectionDesc hProjection).left
  have h1 : localizedEquivariantChernCap X
        (movingBundleOnTrivialQuotient F hF N hProjection)
        ((N.characters.attach.map N.rank).sum) =
      localizedEquivariantChernCap X
        (movingWeightBundle X p N.characters N.bundle)
        ((N.characters.attach.map N.rank).sum) :=
    congrArg (fun E => localizedEquivariantChernCap X E
      ((N.characters.attach.map N.rank).sum))
      (movingBundleOnTrivialQuotient_eq (F := F) (hF := hF) (N := N) (hdesc := hProjection))
  have h2 := localizedEquivariantChernCap_movingWeightBundle X p
    N.characters N.bundle N.rank N.hasRank
  have h3 := movingWeightEulerCap_eq X p
    N.characters N.bundle N.rank N.hasRank
  exact h1.trans (h2.trans h3.symm)

/-- The moving Euler cap of a presentation, computed with the quotient projection, is
independent of the presentation. -/
theorem movingWeightEulerCap_independent
    (l : ℤ)
    (N N' : MovingWeightBundlePresentation r F hF.1
      (V.complex.X l) (V.quasicoherent l) (V.lin l))
    {projectionDesc : _} (hProjection : IsTorsorQuotientCoconeEvaluation (𝟙 (GTor k r)) F F
      (trivialCoherentAction (yonedaGrp.obj (GTor k r)) F.val) (𝟙 _) projectionDesc) :
    movingWeightEulerCap (trivialEquivariantDMStack F hF r)
        (trivialActionQuotientProjection (GTor k r) F projectionDesc hProjection).left
        N.characters N.bundle N.rank N.hasRank =
      movingWeightEulerCap (trivialEquivariantDMStack F hF r)
        (trivialActionQuotientProjection (GTor k r) F projectionDesc hProjection).left
        N'.characters N'.bundle N'.rank N'.hasRank := by
  exact movingWeightEulerCap_independent_of_presentation hF N N'
    (trivialActionQuotientProjection (GTor k r) F projectionDesc hProjection).left

/-- On a connected stack, the moving Euler cap is independent of the finite presentations of
its two moving terms. -/
theorem movingVirtualEulerCap_independent
    [ConnectedSpace (StackPoints (OnBase F).X)]
    (N₀ N₀' : MovingWeightBundlePresentation r F hF.1
      (V.complex.X 0) (V.quasicoherent 0) (V.lin 0))
    (N₁ N₁' : MovingWeightBundlePresentation r F hF.1
      (V.complex.X (-1)) (V.quasicoherent (-1)) (V.lin (-1)))
    {projectionDesc : _} (hProjection : IsTorsorQuotientCoconeEvaluation (𝟙 (GTor k r)) F F
      (trivialCoherentAction (yonedaGrp.obj (GTor k r)) F.val) (𝟙 _) projectionDesc) :
    movingVirtualEulerCap hF V N₀ N₁ hProjection =
      movingVirtualEulerCap hF V N₀' N₁' hProjection := by
  have hcap₀ : localizedEquivariantChernCap (trivialEquivariantDMStack F hF r)
      (movingBundleOnTrivialQuotient F hF N₀ hProjection)
      ((N₀.characters.attach.map N₀.rank).sum) =
      localizedEquivariantChernCap (trivialEquivariantDMStack F hF r)
        (movingBundleOnTrivialQuotient F hF N₀' hProjection)
        ((N₀'.characters.attach.map N₀'.rank).sum) := by
    rw [movingBundle_topChernCap_eq_movingWeightEulerCap hF V 0 N₀ hProjection,
      movingWeightEulerCap_independent hF V 0 N₀ N₀' hProjection]
    exact (movingBundle_topChernCap_eq_movingWeightEulerCap hF V 0 N₀' hProjection).symm
  have hcap₁ : localizedEquivariantChernCap (trivialEquivariantDMStack F hF r)
      (movingBundleOnTrivialQuotient F hF N₁ hProjection)
      ((N₁.characters.attach.map N₁.rank).sum) =
      localizedEquivariantChernCap (trivialEquivariantDMStack F hF r)
        (movingBundleOnTrivialQuotient F hF N₁' hProjection)
        ((N₁'.characters.attach.map N₁'.rank).sum) := by
    rw [movingBundle_topChernCap_eq_movingWeightEulerCap hF V (-1) N₁ hProjection,
      movingWeightEulerCap_independent hF V (-1) N₁ N₁' hProjection]
    exact (movingBundle_topChernCap_eq_movingWeightEulerCap hF V (-1) N₁' hProjection).symm
  have hunit₀ : (movingBundle_topChernCap_isUnit F hF N₀ hProjection).unit =
      (movingBundle_topChernCap_isUnit F hF N₀' hProjection).unit := by
    apply Units.ext
    simpa only [IsUnit.unit_spec] using hcap₀
  have hunit₁ : (movingBundle_topChernCap_isUnit F hF N₁ hProjection).unit =
      (movingBundle_topChernCap_isUnit F hF N₁' hProjection).unit := by
    apply Units.ext
    simpa only [IsUnit.unit_spec] using hcap₁
  simp only [movingVirtualEulerCap]
  exact localizedTwoTermEulerAction_congr (trivialEquivariantDMStack F hF r)
    (movingBundleOnTrivialQuotient F hF N₀ hProjection)
    (movingBundleOnTrivialQuotient F hF N₀' hProjection)
    (movingBundleOnTrivialQuotient F hF N₁ hProjection)
    (movingBundleOnTrivialQuotient F hF N₁' hProjection)
    _ _ _ _
    (movingBundleOnTrivialQuotient_rank F hF N₀ hProjection)
    (movingBundleOnTrivialQuotient_rank F hF N₀' hProjection)
    (movingBundleOnTrivialQuotient_rank F hF N₁ hProjection)
    (movingBundleOnTrivialQuotient_rank F hF N₁' hProjection)
    (movingBundle_topChernCap_isUnit F hF N₀ hProjection)
    (movingBundle_topChernCap_isUnit F hF N₀' hProjection)
    (movingBundle_topChernCap_isUnit F hF N₁ hProjection)
    (movingBundle_topChernCap_isUnit F hF N₁' hProjection)
    hunit₀ hunit₁

end HodgeAtoms

