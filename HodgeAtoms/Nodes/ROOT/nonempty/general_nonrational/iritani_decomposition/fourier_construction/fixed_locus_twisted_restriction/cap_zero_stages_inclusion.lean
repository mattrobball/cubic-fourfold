module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_zero_stages_data
public import HodgeAtoms.Nodes.Concepts.fixed_component_localization_inclusion
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

open TauCeti.AlgebraicGeometry.Spaces AlgebraicTopology.Singular
open scoped TensorProduct Classical
namespace HodgeAtoms.BigJAssembly
open HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Quo[" F "]" => stackActionQuotient Tgrp (F).stack (F).action
local notation "FLF[" M "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor _))) M
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)
local notation "Eu[" X ", " π ", " E ", " n ", " χ "]" =>
  localizedEquivariantChowCap X
    (characterWeightEulerFactor X (stackFiniteLocallyFree_pullback π E) n χ)

open CategoryTheory.Pretriangulated

local notation "EndCap[" X "]" => Module.End (Localization (equivariantChowDenominators 1))
  (LocalizedEquivariantChow X)
set_option cleanup.letToHave false

local notation "SpecC" => Spec (CommRingCat.of ℂ)
local notation "Lloc" => Localization (equivariantChowDenominators.{0} 1)
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor

local notation "Rep(" V ")" => StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj V)
local notation "real" => complexAlgebraicSpaceRealization
local notation "Laur" => LaurentPolynomial ℂ

local notation "PB(" a ")" => (ordinaryCohomologyPullback ℂ (complexAlgebraicSpaceRealization.map a).hom).toRingHom

local notation "Twist[" X ", " L ", " V ", " χ "]" =>
  (List.map (fun i => stackFiniteLocallyFree_tensor (V i)
    (stackFiniteLocallyFree_pullback (stackActionQuotientForget Tgrp (X).stack (X).action).left
      (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift (Fin 1))).symm (χ i)))) L).foldr
        stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero _)

open CategoryTheory.Pretriangulated

/-- `Two[K, E₁, E₀]`: the complex `K` lies in degrees `-1` and `0`, its terms are bundles, and `E₁`
and `E₀` realize the duals of its two terms. -/
local notation "Two[" K ", " E₁ ", " E₀ "]" =>
  ((K).IsStrictlyGE (-1) ∧ (K).IsStrictlyLE 0 ∧ FLF[(K).X (-1)] ∧ FLF[(K).X 0] ∧
    Nonempty (EtaleOf E₁ ≅ ((K).X (-1)).dual) ∧ Nonempty (EtaleOf E₀ ≅ ((K).X 0).dual))
local notation "Idx" => (Fin 1 →₀ ℤ)

/-- The stages with no nodes on a connected component of the fixed stack, taking the
identification of the central weights for every choice of weight summands. -/
theorem capZeroStagesOfInclusion (stages : StageConstruction) :
    ∀
    (emb : (Fin 1 →₀ ℤ) ↪ (Fin 1 →₀ ℤ))
    {U₀ : AffineEquivariantDMStack ℂ 1} {L₀ : StackOver (Spec (CommRingCat.of ℂ))}
    {ev : StackOver.Hom L₀ U₀.toStackOver} {c : ConnectedComponents (StackPoints L₀.X)}
    (I : FixedComponentLocalizationInclusion U₀ ev c)
    [ConnectedSpace (StackPoints (OnBase I.stack).X)]
    (E : DerivedCategory (DifferentialStackModules (OnBase I.stack).X))
    (desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of ℂ)) (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))).X
      I.isDM.1 (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) I.stack) E
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) (OnBase I.stack) I.isDM.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) (OnBase I.stack) I.isDM.1)
      (smallEtaleHasDerivedCategory _))
    (G : FppfSliceStack (Spec (CommRingCat.of ℂ))) (hg : IsSeparatedDMFiniteType (OnBase G))
    {desc' : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) G G
      (trivialCoherentAction (yonedaGrp.obj Tgrp) G.val) (𝟙 _) desc')
    (g : StackOver.Hom (OnBase G) (OnBase I.stack))
    (Q₀ : FppfSliceStack (Spec (CommRingCat.of ℂ))) (hQ : IsSeparatedDMFiniteType (OnBase Q₀))
    {dQ : _} (hdQ : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) Q₀ Q₀
      (trivialCoherentAction (yonedaGrp.obj Tgrp) Q₀.val) (𝟙 _) dQ)
    (inc : StackOver.Hom (OnBase G) (OnBase Q₀))
    (m : ℕ) (free : Finset (Fin m)) (e : Fin m → ℕ) (kQ : ℤ)
    (zQ : rationalChowGroup (OnBase Q₀).X kQ →+
      LocalizedEquivariantChow (trivialEquivariantDMStack Q₀ hQ 1))
    (V₀ : Fin (m+1) → StackFiniteLocallyFreeModule (Quo[trivialEquivariantDMStack G hg 1]).X)
    (U R : Fin m → StackFiniteLocallyFreeModule (Quo[trivialEquivariantDMStack G hg 1]).X),
    ∀ (_hemb : emb 0 = 0)
      (π : StackInGroupoids.Hom (Quo[trivialEquivariantDMStack I.stack I.isDM 1]).X (OnBase I.stack).X)
      (corr : LocalizedEquivariantChow (trivialEquivariantDMStack I.stack I.isDM 1) →
        LocalizedEquivariantChow (trivialEquivariantDMStack I.stack I.isDM 1)),
    (∀ y, RestrictedMovingEulerCorrection 1 I.stack I.isDM E desc (trivialEquivariantDMStack I.stack I.isDM 1)
      π y (corr y)) →
    let X := trivialEquivariantDMStack G hg 1
    let _Y := OnBase G
    let q := (trivialActionQuotientProjection Tgrp G desc' hd).left
    let Q := trivialEquivariantDMStack Q₀ hQ 1
    let πQ := (trivialActionQuotientProjection Tgrp Q₀ dQ hdQ).left
    ∀ (_gp : GeometricPoint (OnBase G).X)
    (B₁ Bzero : (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase Q₀).X) (c₁ c₀ : (Fin 1 →₀ ℤ) → ℕ)
    (_r₁ : ∀ i x, ∀ t : x.base, ((B₁ i).pullback x).rank t = c₁ i)
    (_r₀ : ∀ i x, ∀ t : x.base, ((Bzero i).pullback x).rank t = c₀ i)
    (supp₀ : List (Fin 1 →₀ ℤ)) (_hs₀ : 0 ∉ supp₀)
    (u : Fin 0 ↪ Fin m) (_hfree : free = (Finset.univ.map u)ᶜ),
    let χ := fun i => Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
    (∀ xQ : rationalChowGroup (OnBase Q₀).X kQ,
    let yQ := localizedHomogeneousChowClass Q kQ (trivialEquivariantChowLift 1 Q₀ hQ hdQ kQ xQ)
    (∀ L : List (Fin 1 →₀ ℤ), L.Nodup → 0 ∉ L → supp₀ ⊆ L →
      (L.map fun i => Eu[Q, πQ, Bzero i, c₀ i, χ i]).prod (zQ xQ) =
        (L.map fun i => Eu[Q, πQ, B₁ i, c₁ i, χ i]).prod yQ)) →
    ∀ A : Idx → DerivedCategory (DifferentialStackModules (OnBase G).X),
    (∀ i, ∃ K : CochainComplex (DifferentialStackModules (OnBase G).X) ℤ,
      Two[K, stackFiniteLocallyFree_pullback inc.left (B₁ i),
        stackFiniteLocallyFree_pullback inc.left (Bzero i)] ∧
      Nonempty (DerivedCategory.Q.obj K ≅ A i)) →
    (∀ i, i ≠ 0 → i ∉ Set.range emb → IsZero (A i)) →
    ∀ (Z : Idx → DerivedCategory (DifferentialStackModules (OnBase G).X)),
    (∀ i, Nonempty (Z i ≅ A i)) →
        (∀ (W : SplitTorusWeightSummandsObjData 1 I.stack I.isDM.1 E desc) (j : Idx), j ≠ 0 →
      Nonempty ((dmStackDerivedPullback g.left I.isDM.1 hg.1).obj (W.summand (Multiplicative.ofAdd j)) ≅
        Z (emb j))) →
    Stages emb I.stack I.isDM E desc G hg hd g Q₀ hQ hdQ inc m free e kQ zQ V₀ U R := by
  intro emb U₀ L₀ ev c I conn E desc G hg desc' hd g Q₀ hQ dQ hdQ inc m free e kQ zQ V₀ U R hem
    π corr hm X Y q Q πQ gp B₁ Bzero c₁ c₀ r₁ r₀ supp hs u hfree χ eu A pres miss Z iso hit
  exact capZeroStagesOfData stages emb I.stack I.isDM E desc G hg hd g Q₀ hQ hdQ inc m free e kQ zQ
    V₀ U R hem π corr hm gp B₁ Bzero c₁ c₀ r₁ r₀ supp hs u hfree eu A pres miss Z iso
    I.isDM.1 hit

end HodgeAtoms.BigJAssembly
