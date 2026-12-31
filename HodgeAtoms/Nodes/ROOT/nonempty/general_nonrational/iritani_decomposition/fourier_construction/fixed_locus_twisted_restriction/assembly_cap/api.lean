module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_cap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_cap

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
/-- The existential stage data, in elimination form to avoid deeply nested case splits. -/

local notation "chr" => TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
local notation "wt" => fun i : Fin 1 →₀ ℤ => Finsupp.embDomain
  (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
theorem stages_iff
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
    (U R : Fin m → StackFiniteLocallyFreeModule (Quo[trivialEquivariantDMStack G hg 1]).X) :
    Stages emb F hF E desc G hg hd g Q₀ hQ hdQ inc m free e kQ zQ V₀ U R ↔
  ∀ P : Prop, (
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
    (W₁ W₀ : Fin 2 → (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase G).X)
    (w₁ w₀ : Fin 2 → (Fin 1 →₀ ℤ) → ℕ)
    (N S : Fin q₀ → (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase G).X)
    (n s : Fin q₀ → (Fin 1 →₀ ℤ) → ℕ)
    (_rW₁ : ∀ j i x, ∀ t : x.base, ((W₁ j i).pullback x).rank t = w₁ j i)
    (_rW₀ : ∀ j i x, ∀ t : x.base, ((W₀ j i).pullback x).rank t = w₀ j i)
    (_rN : ∀ j i x, ∀ t : x.base, ((N j i).pullback x).rank t = n j i)
    (_rS : ∀ j i x, ∀ t : x.base, ((S j i).pullback x).rank t = s j i)
    (_last₁ : W₁ 1 = fun i => stackFiniteLocallyFree_pullback inc.left (B₁ i))
    (_last₀ : W₀ 1 = fun i => stackFiniteLocallyFree_pullback inc.left (Bzero i))
    (_lw₁ : w₁ 1 = c₁) (_lw₀ : w₀ 1 = c₀)
    (K : Fin 2 → (Fin 1 →₀ ℤ) → CochainComplex (DifferentialStackModules (OnBase G).X) ℤ)
    (_hK : ∀ j, ∀ i ≠ 0, Two[K j i, W₁ j i, W₀ j i])
    (_tri : ∀ i ≠ 0, FilteredCut (OnBase G).X
      ((List.ofFn fun j => N j i).foldr stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero _))
      (fun j => S j i)
      (K 0 i) (K 1 i))
    (_link : ∀ i : Fin 1 →₀ ℤ, i ≠ 0 → Nonempty ((dmStackDerivedPullback g.left hF.1 hg.1).obj
      ((mkSplitTorusWeightSummandsObjData 1 F hF.1 E desc).summand (Multiplicative.ofAdd i)) ≅
        DerivedCategory.Q.obj (K 0 (emb i))))
    (_ : ∀ i ∉ Set.range emb, IsZero (DerivedCategory.Q.obj (K 0 i))),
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
    P) → P := Iff.rfl

variable {r : Request}

theorem capGeometry_iff (a : Tower r) (B₀ : StackOver SpecC) (hB : IsSeparatedDMFiniteType B₀)
    (incB : StackOver.Hom B₀ (OnBase a.X))
    (F : FppfSliceStack SpecC) (hF : IsSeparatedDMFiniteType (OnBase F))
    [ConnectedSpace (StackPoints (OnBase F).X)] (qF : StackOver.Hom B₀ (OnBase F))
    {B : Over (AlgSpace.ofScheme.obj SpecC)}
    (πF : StackOver.Hom ((OnBase F)) (StackOver.ofAlgSpace B))
    (hcF : coarseModuliSpaceDMStack ((OnBase F)) hF.1 hF.2.1 hF.2.2 B.left πF.left)
    (coeff : Lloc →+* Laur)
    (poly : Polynomial (OrdinaryCohomologyRing ((real).obj B) ℂ))
    (cap : EndCap[trivialEquivariantDMStack F hF 1])
    (E : DerivedCategory (DifferentialStackModules (OnBase F).X))
    (desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of ℂ)) (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))).X
      hF.1 (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) F) E
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _))
    {dQ : _} (hdQ : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) a.X a.X
      (trivialCoherentAction (yonedaGrp.obj Tgrp) a.X.val) (𝟙 _) dQ) :
    CapGeometry a B₀ hB incB F hF qF πF hcF coeff poly cap E desc hdQ ↔
    let Q₀ := a.X
    let hQ := a.hX
    let kQ := a.k
    let m := r.s
    let free := r.free
    let k₀ := r.k₀
    let j := r.j
    let φ := a.ψ
    let DQ := a.E
    let uQ := a.u
    let zQ := a.z
    let testQ := a.test
    ∀ (dπ : _) (hdπ : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) F F
        (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) (𝟙 _) dπ)
    (corr : LocalizedEquivariantChow (trivialEquivariantDMStack F hF 1) →
      LocalizedEquivariantChow (trivialEquivariantDMStack F hF 1))
    (_hm : ∀ x, RestrictedMovingEulerCorrection 1 F hF E desc (trivialEquivariantDMStack F hF 1)
      (trivialActionQuotientProjection Tgrp F dπ hdπ).left x (corr x))
    (G : FppfSliceStack (Spec (CommRingCat.of ℂ))) (hg : IsSeparatedDMFiniteType (OnBase G))
    (cov : StackOver.Hom (OnBase G) B₀) (_ : cov.left.IsFiberwiseEquiv)
    (_ : IsProperMorphismDMStacks hg hB cov)
    (desc' : _) (hd : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) G G
      (trivialCoherentAction (yonedaGrp.obj Tgrp) G.val) (𝟙 _) desc')
    (g : StackOver.Hom (OnBase G) (OnBase F))
    (inc : StackOver.Hom (OnBase G) (OnBase Q₀)) (_properInc : IsProperMorphismDMStacks hg hQ inc)

    (_ : IsProperMorphismDMStacks hg hF g)
    (_ : @Iso _ Pseudofunctor.StrongTrans.homCategory (cov.left.vcomp incB.left) inc.left)
    (_ : @Iso _ Pseudofunctor.StrongTrans.homCategory (cov.left.vcomp qF.left) g.left),
    let X := trivialEquivariantDMStack G hg 1
    let _Y := OnBase G
    let q := (trivialActionQuotientProjection Tgrp G desc' hd).left
    let Q := trivialEquivariantDMStack Q₀ hQ 1
    let πQ := (trivialActionQuotientProjection Tgrp Q₀ dQ hdQ).left
    ∀ (inc₀ : X.action.action ⟶ Q.action.action)
      (_hi : IsProperMorphismDMStacks X.isDM Q.isDM
        (coherentActionUnderlyingMap Tgrp X.stack X.action Q.stack Q.action inc₀)),
    ∀ (_ : @Iso _ Pseudofunctor.StrongTrans.homCategory (q.vcomp inc.left)
      ((equivariantQuotientMap X Q inc₀).vcomp πQ)),
    let Z := trivialEquivariantDMStack F hF 1
    let T := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
    let π := (trivialActionQuotientProjection Tgrp F dπ hdπ).left
    ∀ (f : X.action.action ⟶ Z.action.action)
      (_hf : IsProperMorphismDMStacks X.isDM Z.isDM
        (coherentActionUnderlyingMap T X.stack X.action Z.stack Z.action f)),
    ∀ (_ : @Iso _ Pseudofunctor.StrongTrans.homCategory (q.vcomp g.left)
      ((equivariantQuotientMap X Z f).vcomp π)),
    ∀ P : Prop, (
    let p := equivariantQuotientMap X Q inc₀
    ∀ (VQ : Fin (m+1) → StackFiniteLocallyFreeModule (Quo[Q]).X)
      (UQ RQ : Fin m → StackFiniteLocallyFreeModule (Quo[Q]).X) (e : Fin m → ℕ),
    (∀ i, φ i = localizedEquivariantChernCap Q (VQ i) 1) →
    (∀ i ∉ free, DQ i = localizedEquivariantChernCap Q (RQ i) (e i)) →
    (∀ i ∉ free, (uQ i : EndCap[Q]) = localizedEquivariantChernCap Q (UQ i) 1) →
    (∀ i ∉ free, ∀ x, ∀ t : x.base, ((UQ i).pullback x).rank t = 1) →
    (∀ i ∉ free, ∀ x, ∀ t : x.base, ((RQ i).pullback x).rank t = e i) →
    let V₀ := fun i => stackFiniteLocallyFree_pullback p (VQ i)
    let U := fun i => stackFiniteLocallyFree_pullback p (UQ i)
    let R := fun i => stackFiniteLocallyFree_pullback p (RQ i)
    ∀ u' : Fin m → (EndCap[X])ˣ,
    (∀ i ∉ free, IsNilpotent (localizedEquivariantChernCap X (V₀ i.castSucc) 1)) →
    (∀ i ∉ free, (u' i : EndCap[X]) = localizedEquivariantChernCap X (U i) 1) →
    (∀ i x, ∀ t : x.base, ((VQ i).pullback x).rank t = 1) →
    ∀ (b : ℕ) (σ : Fin b → Fin m)
    (_uniq : ∀ i ∈ free, ∃! a, σ a = i)
    (k : Fin b → ℕ) (_hk : ∀ a, σ a ∈ free → k₀ (σ a) = k a)
    (L₀ : Fin (b+1) → StackFiniteLocallyFreeModule (Quo[Z]).X)
    (A₀ : Fin b → StackFiniteLocallyFreeModule (Quo[Q]).X)
    (_hl : ∀ i x, ∀ t : x.base, ((L₀ i).pullback x).rank t = 1)
    (_ha : ∀ i x, ∀ t : x.base, ((A₀ i).pullback x).rank t = 1),
    let pb := fun i => stackFiniteLocallyFree_pullback (equivariantQuotientMap X Z f) (L₀ i)
    let br := fun i => stackFiniteLocallyFree_pullback (equivariantQuotientMap X Q inc₀) (A₀ i)
    (∀ i : Fin b, σ i ∈ free → Nonempty (((pb i.castSucc).carrier ≅ (V₀ (σ i).castSucc).carrier))) →
    Nonempty (((pb (Fin.last b)).carrier ≅ (V₀ (Fin.last m)).carrier)) →
    (∀ i : Fin b, σ i ∉ free → Nonempty (((pb i.castSucc).carrier ≅ (br i).carrier))) →
    let _all := (List.ofFn fun a => localizedEquivariantChernCap Z (L₀ a) 1 ^
      Fin.snoc (α := fun _ => ℕ) k j a).reverse.prod
    let other := (List.ofFn fun a => if σ a ∈ free then 1 else
      localizedEquivariantChernCap Q (A₀ a) 1 ^ k a).prod
    ∀
    (newC : Lloc →+* Laur) (τ : Tgrp ⟶ Tgrp) (_ : TauCeti.GroupScheme.IsIsogeny τ)
    (α α' : ULift.{0} (Fin 1) →₀ ℤ)
    (_ : τ ≫ chr α = chr α')
    (_ : coeff (algebraMap _ Lloc (equivariantChowCharacterGenerator (r := 1) α)) = LaurentPolynomial.T 1)
    (_ : newC (algebraMap _ Lloc (equivariantChowCharacterGenerator (r := 1) α')) = LaurentPolynomial.T 1)
    (emb : (Fin 1 →₀ ℤ) ↪ (Fin 1 →₀ ℤ)) (_ : emb 0 = 0)
    (_ : ∀ i, τ ≫ chr (wt i) = chr (wt (emb i)))
    (Lold : Fin (b+1) → StackFiniteLocallyFreeModule (Quo[Z]).X),
    let eu := fun E a => localizedEquivariantChowCap Z (characterWeightEulerFactor Z
      (stackFiniteLocallyFree_pullback π E) 1 a)
    (∀ i, ∃ B a a', τ ≫ chr a = chr a' ∧ localizedEquivariantChernCap Z (Lold i) 1 = eu B a ∧
      localizedEquivariantChernCap Z (L₀ i) 1 = eu B a') →
    let old := (List.ofFn fun a => localizedEquivariantChernCap Z (Lold a) 1 ^
      Fin.snoc (α := fun _ => ℕ) k j a).reverse.prod
    cap = old →
    ∀ (_pG : dmFiniteTypeProperStacks.IsProperStack (OnBase G))
    (pQ : dmFiniteTypeProperStacks.IsProperStack ((OnBase Q₀)))
    (A C : Over (AlgSpace.ofScheme.obj SpecC)) (πG : StackOver.Hom ((OnBase G)) (StackOver.ofAlgSpace A))
    (_hcG : coarseModuliSpaceDMStack ((OnBase G)) hg.1 hg.2.1 hg.2.2 A.left πG.left)
    (πC : StackOver.Hom ((OnBase Q₀)) (StackOver.ofAlgSpace C))
    (hcQ : coarseModuliSpaceDMStack ((OnBase Q₀)) hQ.1 hQ.2.1 hQ.2.2 C.left πC.left)
    (Y : Over SpecC) [MulAction ℂˣ (ComplexPoint Y)] [ContinuousSMul ℂˣ (ComplexPoint Y)],
    ∀ (pY : Fin (b+1) → StackOver.Hom (OnBase F) Rep(Y))
      (qY : Fin (b+1) → StackOver.Hom (OnBase Q₀) Rep(Y))
      (_eq : ∀ l V x, (pt(pY l,V).obj (pt(g,V).obj x)).down.as =
        (pt(qY l,V).obj (pt(inc,V).obj x)).down.as),
    let V := (real).obj B
    let W := (real).obj C
    letI : MulAction ℂˣ V := Action.instMulAction (Action.trivial (V := Type) ℂˣ V)
    letI : ContinuousSMul ℂˣ V := trivialTorusAction_continuousSMul V
    letI : MulAction ℂˣ W := Action.instMulAction (Action.trivial (V := Type) ℂˣ W)
    letI : ContinuousSMul ℂˣ W := trivialTorusAction_continuousSMul W
    let j := (IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap Y (𝟙 _)).hom
      (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y)).symm.toContinuousMap
    let evF := fun l => j.comp ((real).map (coarseModuliFactorOver hF πF hcF (pY l)).val).hom
    let evQ := fun l => j.comp ((real).map (coarseModuliFactorOver hQ πC hcQ (qY l)).val).hom
    ∀ (hp : ∀ l (t : ℂˣ) (x : V), evF l (t • x) = t • evF l x)
      (hq' : ∀ l (t : ℂˣ) (x : W), evQ l (t • x) = t • evQ l x)
      (β : Fin b → BorelCohomologyRing (ComplexPoint Y) ℂ) (z : BorelCohomologyRing (ComplexPoint Y) ℂ),
    let r := fun l y => (borelTrivialActionPolynomialEquiv V (fun _ _ => rfl)).symm
      (borelCohomologyRingPullback (R := ℂ) (evF l) (hp l) y)
    let s := fun l y => (borelTrivialActionPolynomialEquiv W (fun _ _ => rfl)).symm
      (borelCohomologyRingPullback (R := ℂ) (evQ l) (hq' l) y)
    let pFword := (List.ofFn fun l => r l.castSucc (β l)).prod * r (Fin.last b) z
    let pQw := (List.ofFn fun l => s l.castSucc (β l)).prod * s (Fin.last b) z
    poly = pFword →
    (∀ x, testQ x = bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj C)
      (localizedTrivialActionBettiCycleClass 1 Q₀ hQ pQ πC hcQ newC (other x)) pQw) →
    Stages emb F hF E desc G hg hd g Q₀ hQ hdQ inc m free e kQ zQ V₀ U R →
    P) → P := Iff.rfl

end HodgeAtoms.BigJAssembly
