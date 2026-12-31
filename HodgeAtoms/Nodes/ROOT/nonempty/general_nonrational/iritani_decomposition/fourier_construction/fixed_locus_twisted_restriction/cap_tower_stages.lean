module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_weight_cut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_tower_lines
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_tower
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_stage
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

/-- The moving and smoothing stages for a tower with specified attaching lines,
central cotangents and normal bundles. Enlarge the Euler support by the normal
and smoothing characters before applying the ordered weight comparison. -/
theorem capTowerStages (stages : StageConstruction) :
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
    (B₁ Bzero : (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase Q₀).X) (c₁ c₀ : (Fin 1 →₀ ℤ) → ℕ)
    (_r₁ : ∀ i x, ∀ t : x.base, ((B₁ i).pullback x).rank t = c₁ i)
    (_r₀ : ∀ i x, ∀ t : x.base, ((Bzero i).pullback x).rank t = c₀ i)
    (supp₀ : List (Fin 1 →₀ ℤ)) (_hs₀ : 0 ∉ supp₀)
    (q₀ : ℕ) (u : Fin q₀ ↪ Fin m) (_hfree : free = (Finset.univ.map u)ᶜ)
    (K : (Fin 1 →₀ ℤ) → CochainComplex (DifferentialStackModules (OnBase G).X) ℤ)
    (_hK : ∀ i ≠ 0, Two[K i, stackFiniteLocallyFree_pullback inc.left (B₁ i),
        stackFiniteLocallyFree_pullback inc.left (Bzero i)]),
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
    WeightCut emb F hF E desc G hg g q₀ N S K →
    let V := fun i => PB πQ (C i)
    let T := fun j => stackFiniteLocallyFree_tensor (PB πQ (D j))
      (PB (stackActionQuotientForget Tgrp Q.stack Q.action).left
        (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift (Fin 1))).symm (b j)))
    let U := Function.extend u T (fun i => V i.castSucc)
    let R₀ := fun j => Twist[Q, l, (fun a => PB πQ (B j a)), (fun a : W => a.val • ζ)]
    let R := Function.extend u R₀ (fun _ => stackFiniteLocallyFree_zero _)
    let e := fun _ : Fin m => (l.map d).sum
    let p := equivariantQuotientMap X Q f
    (∀ i ∉ free, ∀ x t, ((R i).pullback x).rank t = e i) ∧
    (∀ j, localizedEquivariantChernCap Q (R (u j)) (e (u j)) = localizedEquivariantChowCap Q
      (l.map (fun a => characterWeightEulerFactor Q (PB πQ (B j a)) (d a) (a.val • ζ))).prod) ∧
    Stages emb F hF E desc G hg hd g Q₀ hQ hdQ inc m free e kQ zQ
      (fun i => PB p (V i)) (fun i => PB p (U i)) (fun i => PB p (R i)) := by
  intro emb F hF conn E desc G hg desc' hd g Q₀ hQ dQ hdQ inc m free kQ zQ hem π corr hm
    X Y q Q πQ gp B₁ Bzero c₁ c₀ r₁ r₀ supp hs q₀ u hfree K hK χ eu
    f sq W hw ζ hz l hl hall B d hr C D hc hd' b κ hk hb iN N S cut V T U R₀ R e p
  have normal (j) := bigJFixed_normal_stage hw ζ hz X Q f q πQ inc.left sq l hl hall (B j) d (hr j)
  have smooth (j) := smoothingTower X Q q πQ inc.left f sq (C (u j).castSucc)
    (D j) (hc _) (hd' j) (b j) (κ j) (hk j) (hb j)
  have r (j) : R (u j) = R₀ j := u.injective.extend_apply _ _ _
  have t (j) : U (u j) = T j := u.injective.extend_apply _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨j,rfl⟩ : ∃ j, u j = i := by simpa [hfree] using hi
    rw [r]
    exact (normal j).1
  · intro j
    rw [r]
    exact (normal j).2.1
  let sup := supp ++ l.map iN ++ List.ofFn κ
  have he : 0 ∉ l.map iN := by
    obtain ⟨_,ne,_⟩ := bigJFixed_central_character hw ζ hz
    exact fun h => (List.mem_map.mp h).elim fun a ha => ne a ha.2
  have hsup : 0 ∉ sup := by simp [sup, hs, he, hk]
  have left : supp ⊆ sup := fun i h => List.mem_append_left _ (List.mem_append_left _ h)
  have mid : l.map iN ⊆ sup := fun i h => List.mem_append_left _ (List.mem_append_right _ h)
  have right (j) : κ j ∈ sup := List.mem_append_right _ (by simp)
  refine stages.build emb F hF E desc G hg hd g Q₀ hQ hdQ inc m free e kQ zQ _ _ _
    hem π corr hm gp B₁ Bzero c₁ c₀ r₁ r₀ sup hsup q₀ u hfree N S
    (fun _ => Function.extend iN d (fun _ => 0)) (fun j i => if i = κ j then 1 else 0)
    (fun j => (normal j).2.2.2.1) (fun j => (smooth j).2.1) K hK cut.out
    (fun x L hL hn hsub => eu x L hL hn (fun _ h => hsub (left h))) ?_ ?_
  · intro L hL _ hsub j
    rw [r]
    exact (normal j).2.2.2.2.2 L hL (fun _ h => hsub (mid h))
  · intro L hL _ hsub j
    rw [t]
    exact (smooth j).2.2.2 L hL (hsub (right j))

end HodgeAtoms.BigJAssembly
