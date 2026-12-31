module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_cap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.filtered_path
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_euler.api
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

/-- From the ordered weight triangles, the actual moving correction and the two
bundles at each node, construct the two-term complexes used by the cap comparison. -/
structure StageConstruction : Prop where
  build :
    ∀
    (emb : (Fin 1 →₀ ℤ) ↪ (Fin 1 →₀ ℤ))
    (F : FppfSliceStack (Spec (CommRingCat.of ℂ))) (hF : IsSeparatedDMFiniteType (OnBase F))
    [ConnectedSpace (StackPoints (OnBase F).X)]
    (E : DerivedCategory (DifferentialStackModules (OnBase F).X))
    (desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of ℂ)) (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))).X
      hF.1 (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) F) E
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _))
    (G : FppfSliceStack (Spec (CommRingCat.of ℂ))) (hg : IsSeparatedDMFiniteType (OnBase G))
    {desc' : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) G G
      (trivialCoherentAction (yonedaGrp.obj Tgrp) G.val) (𝟙 _) desc')
    (g : StackOver.Hom (OnBase G) (OnBase F))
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
      (π : StackInGroupoids.Hom (Quo[trivialEquivariantDMStack F hF 1]).X (OnBase F).X)
      (corr : LocalizedEquivariantChow (trivialEquivariantDMStack F hF 1) →
        LocalizedEquivariantChow (trivialEquivariantDMStack F hF 1)),
    (∀ y, RestrictedMovingEulerCorrection 1 F hF E desc (trivialEquivariantDMStack F hF 1)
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
    (q₀ : ℕ) (u : Fin q₀ ↪ Fin m) (_hfree : free = (Finset.univ.map u)ᶜ)
    (N S : Fin q₀ → (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase G).X)
    (n s : Fin q₀ → (Fin 1 →₀ ℤ) → ℕ)
    (_rN : ∀ j i x, ∀ t : x.base, ((N j i).pullback x).rank t = n j i)
    (_rS : ∀ j i x, ∀ t : x.base, ((S j i).pullback x).rank t = s j i)
    (K : (Fin 1 →₀ ℤ) → CochainComplex (DifferentialStackModules (OnBase G).X) ℤ)
    (_hK : ∀ i ≠ 0, Two[K i, stackFiniteLocallyFree_pullback inc.left (B₁ i),
        stackFiniteLocallyFree_pullback inc.left (Bzero i)]),
    let D := DifferentialStackModules (OnBase G).X
    (∀ i : Fin 1 →₀ ℤ, i ≠ 0 →
      ∃ (A₀ A₁ : DerivedCategory D),
        (∀ j, emb j = i → Nonempty ((dmStackDerivedPullback g.left hF.1 hg.1).obj
          ((mkSplitTorusWeightSummandsObjData 1 F hF.1 E desc).summand (Multiplicative.ofAdd j)) ≅ A₀)) ∧
        (i ∉ Set.range emb → IsZero A₀) ∧ Nonempty (A₁ ≅ DerivedCategory.Q.obj (K i)) ∧
        ((q₀ = 0 ∧ Nonempty (A₀ ≅ A₁)) ∨
        ∃ (NT : DerivedCategory D) (WN : Fin q₀ → DerivedCategory D)
          (P R₀ : Fin q₀ → D) (M : DerivedCategory D)
          (a : NT ⟶ A₁) (b : A₁ ⟶ M) (δ : M ⟶ NT⟦(1 : ℤ)⟧) (c : A₀ ⟶ M),
          Triangle.mk a b δ ∈ distTriang (DerivedCategory D) ∧
          TrianglePath (List.ofFn fun j => (DerivedCategory.singleFunctor D 0).obj (R₀ j)) c ∧
          Nonempty (NT ≅ ⨁ WN) ∧
          (∀ j, Nonempty (WN j ≅ (DerivedCategory.singleFunctor D 0).obj (P j))) ∧
          (∀ j, FLF[P j]) ∧ (∀ j, FLF[R₀ j]) ∧
          (∀ j, Nonempty (EtaleOf (N j i) ≅ (P j).dual)) ∧
          (∀ j, Nonempty (EtaleOf (S j i) ≅ (R₀ j).dual)))) →
    let χ := fun i => Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
    (∀ xQ : rationalChowGroup (OnBase Q₀).X kQ,
    let yQ := localizedHomogeneousChowClass Q kQ (trivialEquivariantChowLift 1 Q₀ hQ hdQ kQ xQ)
    (∀ L : List (Fin 1 →₀ ℤ), L.Nodup → 0 ∉ L → supp₀ ⊆ L →
      (L.map fun i => Eu[Q, πQ, Bzero i, c₀ i, χ i]).prod (zQ xQ) =
        (L.map fun i => Eu[Q, πQ, B₁ i, c₁ i, χ i]).prod yQ)) →
    (∀ L : List (Fin 1 →₀ ℤ), L.Nodup → 0 ∉ L → supp₀ ⊆ L → ∀ j, (L.map (n j)).sum = e (u j) ∧
      Nonempty (Twist[X, L, (fun i => stackFiniteLocallyFree_pullback q (N j i)), χ].carrier ≅
        (R (u j)).carrier)) →
    (∀ L : List (Fin 1 →₀ ℤ), L.Nodup → 0 ∉ L → supp₀ ⊆ L → ∀ j, (L.map (s j)).sum = 1 ∧
      Nonempty (Twist[X, L, (fun i => stackFiniteLocallyFree_pullback q (S j i)), χ].carrier ≅
        (stackFiniteLocallyFree_dual
          (stackFiniteLocallyFree_tensor (V₀ (u j).castSucc) (U (u j)))).carrier)) →
    Stages emb F hF E desc G hg hd g Q₀ hQ hdQ inc m free e kQ zQ V₀ U R

end HodgeAtoms.BigJAssembly
