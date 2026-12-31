module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_positive_stages
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_cut_ordered
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_two
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.twist_square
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
local notation "PB" => stackFiniteLocallyFree_pullback
local notation "Idx" => (Fin 1 →₀ ℤ)
local notation "Char" => (ULift.{0} (Fin 1) →₀ ℤ)


attribute [local instance] Abelian.hasFiniteBiproducts
open scoped ZeroObject

/-- Build the stages from separate presentations for the ordered product
and centre and a triangle diagram whose first summand is the centre. -/
theorem capOrderedStages (stages : StageConstruction) :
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
    (m : ℕ) (free : Finset (Fin m)) (kQ : ℤ)
    (zQ : rationalChowGroup (OnBase Q₀).X kQ →+
      LocalizedEquivariantChow (trivialEquivariantDMStack Q₀ hQ 1)),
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
    {P₁ P₂ : StackInGroupoids.{0}}
    (pK : StackInGroupoids.Hom (OnBase Q₀).X P₁)
    (pD : StackInGroupoids.Hom (OnBase Q₀).X P₂)
    (left right : Idx → StackFiniteLocallyFreeModule P₁)
    (U V : Idx → StackFiniteLocallyFreeModule P₂)
    (c₁ c₀ : Idx → ℕ),
    let B₁ := fun i => stackFiniteLocallyFree_biprod (PB pK (left i)) (PB pD (U i))
    let Bzero := fun i => stackFiniteLocallyFree_biprod (PB pK (right i)) (PB pD (V i))
    ∀ (_r₁ : ∀ i x, ∀ t : x.base, ((B₁ i).pullback x).rank t = c₁ i)
    (_r₀ : ∀ i x, ∀ t : x.base, ((Bzero i).pullback x).rank t = c₀ i)
    (supp₀ : List (Fin 1 →₀ ℤ)) (_hs₀ : 0 ∉ supp₀)
    (q₀ : ℕ) (u : Fin q₀ ↪ Fin m) (_hfree : free = (Finset.univ.map u)ᶜ)
    (R : (Fin 1 →₀ ℤ) → Fin q₀ → DerivedCategory (DifferentialStackModules (OnBase G).X))
    (T : (Fin 1 →₀ ℤ) → DerivedCategory (DifferentialStackModules (OnBase G).X))
    (_arm : ∀ i ≠ 0, ∃ K : CochainComplex (DifferentialStackModules (OnBase G).X) ℤ,
      Two[K,PB (inc.left.vcomp pK) (left i),PB (inc.left.vcomp pK) (right i)] ∧
      Nonempty (DerivedCategory.Q.obj K ≅ ⨁ R i))
    (_centre : ∀ i, ∃ L : CochainComplex (DifferentialStackModules (OnBase G).X) ℤ,
      Two[L,PB (inc.left.vcomp pD) (U i),PB (inc.left.vcomp pD) (V i)] ∧
      Nonempty (DerivedCategory.Q.obj L ≅ T i)),
    let χ := fun i => Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
    (∀ xQ : rationalChowGroup (OnBase Q₀).X kQ,
    let yQ := localizedHomogeneousChowClass Q kQ (trivialEquivariantChowLift 1 Q₀ hQ hdQ kQ xQ)
    (∀ L : List (Fin 1 →₀ ℤ), L.Nodup → 0 ∉ L → supp₀ ⊆ L →
      (L.map fun i => Eu[Q, πQ, Bzero i, c₀ i, χ i]).prod (zQ xQ) =
        (L.map fun i => Eu[Q, πQ, B₁ i, c₁ i, χ i]).prod yQ)) →
    ∀ (f : X.action.action ⟶ Q.action.action)
      (_ : @Iso _ Pseudofunctor.StrongTrans.homCategory (q.vcomp inc.left)
        ((equivariantQuotientMap X Q f).vcomp πQ))
      {W : Finset ℤ} (_ : 0 ∉ W) (ζ : Char) (_ : ζ ≠ 0)
      (l : List W) (_ : l.Nodup) (_ : l.toFinset = Finset.univ)
      (B : Fin q₀ → W → StackFiniteLocallyFreeModule (OnBase Q₀).X)
      (d : W → ℕ) (_ : ∀ j a x t, ((B j a).pullback x).rank t = d a)
      (C : Fin (m+1) → StackFiniteLocallyFreeModule (OnBase Q₀).X)
      (D : Fin q₀ → StackFiniteLocallyFreeModule (OnBase Q₀).X)
      (_ : ∀ j x t, ((C j).pullback x).rank t = 1)
      (_ : ∀ j x t, ((D j).pullback x).rank t = 1)
      (b : Fin q₀ → Char) (κ : Fin q₀ → Idx) (_ : ∀ j, κ j ≠ 0)
      (_ : ∀ j, Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (κ j) = b j),
    let iN := fun a : W => Finsupp.embDomain
      (Equiv.ulift.toEmbedding : ULift.{0} (Fin 1) ↪ Fin 1) (-(a.val • ζ))
    let N := fun j => Function.extend iN (fun a => PB inc.left (B j a)) (fun _ => stackFiniteLocallyFree_zero _)
    let S := fun j i => if i = κ j then stackFiniteLocallyFree_dual
      (stackFiniteLocallyFree_tensor (PB inc.left (C (u j).castSucc)) (PB inc.left (D j)))
      else stackFiniteLocallyFree_zero _
    (let D := DifferentialStackModules (OnBase G).X
    ∀ i : Fin 1 →₀ ℤ, i ≠ 0 →
      ∃ (A₀ A₁ : DerivedCategory D),
        (∀ j, emb j = i → Nonempty ((dmStackDerivedPullback g.left hF.1 hg.1).obj
          ((mkSplitTorusWeightSummandsObjData 1 F hF.1 E desc).summand (Multiplicative.ofAdd j)) ≅ A₀)) ∧
        (i ∉ Set.range emb → IsZero A₀) ∧
        Nonempty (A₁ ≅ ⨁ (Fin.cons (α := fun _ => DerivedCategory D) (T i) (R i))) ∧
        ∃ (NT : DerivedCategory D) (WN : Fin q₀ → DerivedCategory D)
          (P R₀ : Fin q₀ → D) (V W X Y : DerivedCategory D)
          (n : NT ⟶ V) (a : V ⟶ W) (δ : W ⟶ NT⟦(1 : ℤ)⟧)
          (l : A₀ ⟶ W) (t : W ⟶ X) (u : X ⟶ A₀⟦(1 : ℤ)⟧)
          (j : A₁ ⟶ V) (b : V ⟶ Y) (v : Y ⟶ A₁⟦(1 : ℤ)⟧) (d : X ⟶ Y),
          Triangle.mk n a δ ∈ distTriang (DerivedCategory D) ∧
          Triangle.mk l t u ∈ distTriang (DerivedCategory D) ∧
          Triangle.mk j b v ∈ distTriang (DerivedCategory D) ∧
          TrianglePath ((List.ofFn fun k => (DerivedCategory.singleFunctor D 0).obj (R₀ k)).map
            fun O => O⟦(1 : ℤ)⟧) d ∧ a ≫ t ≫ d = b ∧
          Nonempty (NT ≅ ⨁ WN) ∧
          (∀ j, Nonempty (WN j ≅ (DerivedCategory.singleFunctor D 0).obj (P j))) ∧
          (∀ j, FLF[P j]) ∧ (∀ j, FLF[R₀ j]) ∧
          (∀ j, Nonempty (EtaleOf (N j i) ≅ (P j).dual)) ∧
          (∀ j, Nonempty (EtaleOf (S j i) ≅ (R₀ j).dual))) →
    ∀ (node : Fin m → EndCap[Q]) (units : Fin m → (EndCap[Q])ˣ),
    (∀ j, node (u j) = localizedEquivariantChowCap Q
      (l.map (fun a => characterWeightEulerFactor Q (PB πQ (B j a)) (d a) (a.val • ζ))).prod) →
    (∀ j, (units (u j) : EndCap[Q]) = Eu[Q, πQ, D j, 1, b j]) →
    let V := fun i => PB πQ (C i)
    let p := equivariantQuotientMap X Q f
    ∃ (UQ RQ : Fin m → StackFiniteLocallyFreeModule (Quo[Q]).X) (e : Fin m → ℕ),
    (∀ i ∉ free, node i = localizedEquivariantChernCap Q (RQ i) (e i)) ∧
    (∀ i ∉ free, (units i : EndCap[Q]) = localizedEquivariantChernCap Q (UQ i) 1) ∧
    (∀ i ∉ free, ∀ x, ∀ t : x.base, ((UQ i).pullback x).rank t = 1) ∧
    (∀ i ∉ free, ∀ x, ∀ t : x.base, ((RQ i).pullback x).rank t = e i) ∧
    let V₀ := fun i => stackFiniteLocallyFree_pullback p (V i)
    let U := fun i => stackFiniteLocallyFree_pullback p (UQ i)
    let R := fun i => stackFiniteLocallyFree_pullback p (RQ i)
    ∃ u' : Fin m → (EndCap[X])ˣ,
    (∀ i ∉ free, IsNilpotent (localizedEquivariantChernCap X (V₀ i.castSucc) 1)) ∧
    (∀ i ∉ free, (u' i : EndCap[X]) = localizedEquivariantChernCap X (U i) 1) ∧
    Stages emb F hF E desc G hg hd g Q₀ hQ hdQ inc m free e kQ zQ V₀ U R := by
  refine fun emb F hF conn E desc G hg desc' hd g Q₀ hQ dQ hdQ inc m free kQ zQ hem π corr hm
    gp P₁ P₂ pK pD left right U V c₁ c₀ r₁ r₀ supp hs q₀ u hfree R T arm centre eu
    f sq W hw ζ hz l hl hall B d hr C D hc hd' b κ hk hb diag node units hn hu => ?_
  obtain ⟨K,hK,link⟩ := bigJFixed_tower_two inc.left pK pD left right U V R T arm centre
  exact capPositiveStages stages emb F hF E desc G hg hd g Q₀ hQ hdQ inc m free kQ zQ
    hem π corr hm gp _ _ c₁ c₀ r₁ r₀ supp hs q₀ u hfree K hK eu
    f sq hw ζ hz l hl hall B d hr C D hc hd' b κ hk hb
    (weightCutOrdered emb F hF E desc G hg g q₀ _ _ K R T link diag) node units hn hu

end HodgeAtoms.BigJAssembly
