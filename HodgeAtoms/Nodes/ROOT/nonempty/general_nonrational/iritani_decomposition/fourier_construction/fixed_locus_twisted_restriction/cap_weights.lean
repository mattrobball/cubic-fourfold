module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_exchange
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands_public.mkSplitTorusWeightSummandsObjData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.unique.weight_bundles
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_pull

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms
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

local notation "EndCap[" X "]" => Module.End (Localization (equivariantChowDenominators 1))
  (LocalizedEquivariantChow X)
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

/-- The weight data for one ordered component. The complexes `K j i` are the weight pieces of the
obstruction complexes at the successive cuts, from the pullback of the weight pieces of `E` to the
fully cut one, which comes from bundles `B₁`, `B₀` on `Q₀`. For every presentation of `E` there is one
list of characters over which the Euler equation on `Q₀` and the comparison on `G` both hold. -/
theorem bigJFixed_cap_weights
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
    (gp : GeometricPoint (OnBase G).X)
    (Q₀ : FppfSliceStack (Spec (CommRingCat.of ℂ))) (hQ : IsSeparatedDMFiniteType (OnBase Q₀))
    {dQ : _} (hdQ : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) Q₀ Q₀
      (trivialCoherentAction (yonedaGrp.obj Tgrp) Q₀.val) (𝟙 _) dQ)
    (inc : StackOver.Hom (OnBase G) (OnBase Q₀))
    (B₁ B₀ : (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase Q₀).X) (c₁ c₀ : (Fin 1 →₀ ℤ) → ℕ)
    (r₁ : ∀ i x, ∀ t : x.base, ((B₁ i).pullback x).rank t = c₁ i)
    (r₀ : ∀ i x, ∀ t : x.base, ((B₀ i).pullback x).rank t = c₀ i)
    (supp₀ : List (Fin 1 →₀ ℤ)) (hs₀ : 0 ∉ supp₀)
    {m q : ℕ} (u : Fin q ↪ Fin m) (free : Finset (Fin m)) (hfree : free = (Finset.univ.map u)ᶜ)
    (W₁ W₀ : Fin (q + 1) → (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase G).X)
    (w₁ w₀ : Fin (q + 1) → (Fin 1 →₀ ℤ) → ℕ)
    (N S : Fin q → (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase G).X)
    (n s : Fin q → (Fin 1 →₀ ℤ) → ℕ)
    (rW₁ : ∀ j i x, ∀ t : x.base, ((W₁ j i).pullback x).rank t = w₁ j i)
    (rW₀ : ∀ j i x, ∀ t : x.base, ((W₀ j i).pullback x).rank t = w₀ j i)
    (rN : ∀ j i x, ∀ t : x.base, ((N j i).pullback x).rank t = n j i)
    (rS : ∀ j i x, ∀ t : x.base, ((S j i).pullback x).rank t = s j i)
    (last₁ : W₁ (Fin.last q) = fun i => stackFiniteLocallyFree_pullback inc.left (B₁ i))
    (last₀ : W₀ (Fin.last q) = fun i => stackFiniteLocallyFree_pullback inc.left (B₀ i))
    (lw₁ : w₁ (Fin.last q) = c₁) (lw₀ : w₀ (Fin.last q) = c₀)
    (K : Fin (q + 1) → (Fin 1 →₀ ℤ) → CochainComplex (DifferentialStackModules (OnBase G).X) ℤ)
    (hK : ∀ j, ∀ i ≠ 0, Two[K j i, W₁ j i, W₀ j i])
    (tri : ∀ j, ∀ i ≠ 0, ∃ P S' : DifferentialStackModules (OnBase G).X, FLF[P] ∧ FLF[S'] ∧
      Nonempty (EtaleOf (N j i) ≅ P.dual) ∧ Nonempty (EtaleOf (S j i) ≅ S'.dual) ∧
      ∃ (M : DerivedCategory (DifferentialStackModules (OnBase G).X))
      (a : (DerivedCategory.singleFunctor _ 0).obj P ⟶ DerivedCategory.Q.obj (K j.succ i))
      (b : DerivedCategory.Q.obj (K j.succ i) ⟶ M)
      (δ : M ⟶ ((DerivedCategory.singleFunctor _ 0).obj P)⟦(1 : ℤ)⟧)
      (c : (DerivedCategory.singleFunctor _ 0).obj S' ⟶ DerivedCategory.Q.obj (K j.castSucc i))
      (f : DerivedCategory.Q.obj (K j.castSucc i) ⟶ M)
      (ε : M ⟶ ((DerivedCategory.singleFunctor _ 0).obj S')⟦(1 : ℤ)⟧),
      Triangle.mk a b δ ∈ distTriang _ ∧ Triangle.mk c f ε ∈ distTriang _)
    (link : ∀ i : Fin 1 →₀ ℤ, i ≠ 0 → Nonempty ((dmStackDerivedPullback g.left hF.1 hg.1).obj
      ((mkSplitTorusWeightSummandsObjData 1 F hF.1 E desc).summand (Multiplicative.ofAdd i)) ≅
        DerivedCategory.Q.obj (K 0 i))) :
    let X := trivialEquivariantDMStack G hg 1
    let Y := OnBase G
    let q := (trivialActionQuotientProjection Tgrp G desc' hd).left
    let Q := trivialEquivariantDMStack Q₀ hQ 1
    let πQ := (trivialActionQuotientProjection Tgrp Q₀ dQ hdQ).left
    let χ := fun i => Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
    ∀ (zx yx : LocalizedEquivariantChow Q),
    (∀ L : List (Fin 1 →₀ ℤ), L.Nodup → 0 ∉ L → supp₀ ⊆ L →
      (L.map fun i => Eu[Q, πQ, B₀ i, c₀ i, χ i]).prod zx =
        (L.map fun i => Eu[Q, πQ, B₁ i, c₁ i, χ i]).prod yx) →
    ∀ (V₀ : Fin (m + 1) → StackFiniteLocallyFreeModule (Quo[X]).X)
      (U R : Fin m → StackFiniteLocallyFreeModule (Quo[X]).X) (e : Fin m → ℕ)
      (u' : Fin m → (EndCap[X])ˣ),
    (∀ i x, ∀ t : x.base, ((V₀ i).pullback x).rank t = 1) →
    (∀ j x, ∀ t : x.base, ((U (u j)).pullback x).rank t = 1) →
    (∀ j x, ∀ t : x.base, ((R (u j)).pullback x).rank t = e (u j)) →
    (∀ j, (u' (u j) : EndCap[X]) = localizedEquivariantChernCap X (U (u j)) 1) →
    (∀ L : List (Fin 1 →₀ ℤ), L.Nodup → 0 ∉ L → supp₀ ⊆ L → ∀ j, (L.map (n j)).sum = e (u j) ∧
      Nonempty (Twist[X, L, (fun i => stackFiniteLocallyFree_pullback q (N j i)), χ].carrier ≅
        (R (u j)).carrier)) →
    (∀ L : List (Fin 1 →₀ ℤ), L.Nodup → 0 ∉ L → supp₀ ⊆ L → ∀ j, (L.map (s j)).sum = 1 ∧
      Nonempty (Twist[X, L, (fun i => stackFiniteLocallyFree_pullback q (S j i)), χ].carrier ≅
        (stackFiniteLocallyFree_dual
          (stackFiniteLocallyFree_tensor (V₀ (u j).castSucc) (U (u j)))).carrier)) →
    ∀ V : EquivariantVectorBundlePresentation (hDerivedProd := smallEtaleHasDerivedCategory _)
        (hDerivedTriple := smallEtaleHasDerivedCategory _) hF.1
        (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) F)
        (groupSchemeActionProduct_isDeligneMumford
          (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) (OnBase F) hF.1)
        (groupSchemeActionTriple_isDeligneMumford
          (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) (OnBase F) hF.1)
        E desc,
        (∀ l : ℤ, l ≠ -1 → l ≠ 0 → Limits.IsZero (V.complex.X l)) →
        ∀ (B : ℤ → (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase F).X)
          (ρ : ℤ → (Fin 1 →₀ ℤ) → ℕ) (support : List (Fin 1 →₀ ℤ)),
          0 ∉ support → (∀ l χ x, ∀ t : x.base, ((B l χ).pullback x).rank t = ρ l χ) →
          (∀ l χ, Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison
            (OnBase F).X).hom).obj (stackFiniteLocallyFree_toEtale (B l χ)) ≅
            (moduleWeightSubsheaf 1 F hF.1 (V.complex.X l) (V.quasicoherent l) (V.lin l)
              (Multiplicative.ofAdd χ)).dual)) →
    let a := g.left
    ∃ L : List (Fin 1 →₀ ℤ), L.Nodup ∧ 0 ∉ L ∧ support ⊆ L ∧
    let χ := fun i => Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
    let D₁ := fun i => stackFiniteLocallyFree_pullback a (B (-1) i)
    let D₀ := fun i => stackFiniteLocallyFree_pullback a (B 0 i)
    ∃ (B₁ B₀ : (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase Q₀).X)
    (c₁ c₀ : (Fin 1 →₀ ℤ) → ℕ)
    (_ : ∀ i x, ∀ t : x.base, ((B₁ i).pullback x).rank t = c₁ i)
    (_ : ∀ i x, ∀ t : x.base, ((B₀ i).pullback x).rank t = c₀ i),
    let C₁ := fun i => stackFiniteLocallyFree_pullback inc.left (B₁ i)
    let C₀ := fun i => stackFiniteLocallyFree_pullback inc.left (B₀ i)
    let pq := fun (W : (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase Q₀).X) (ranks : (Fin 1 →₀ ℤ) → ℕ) =>
      (L.map fun i => Eu[Q, πQ, W i, ranks i, χ i]).prod
    pq B₀ c₀ zx = pq B₁ c₁ yx ∧
    let w := fun (V : (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule Y.X) (ρ : (Fin 1 →₀ ℤ) → ℕ) (i : (Fin 1 →₀ ℤ)) =>
      Eu[X, q, V i, ρ i, χ i]
    let prod := fun V ρ => (L.map (w V ρ)).prod

    let ψ := fun i => localizedEquivariantChernCap X (V₀ i) 1
    let Euler := fun i => if i ∈ free then (1 : EndCap[X]) else localizedEquivariantChernCap X (R i) (e i)
    let δ := fun i => if i ∈ free then (1 : EndCap[X]) else -ψ i.castSucc - (u' i : EndCap[X])
    let A := (List.ofFn Euler).prod
    let D := (List.ofFn δ).prod
    let a₀ := prod C₀ c₀
    let a₁ := prod C₁ c₁
    let g₀ := prod D₀ (ρ 0)
    let g₁ := prod D₁ (ρ (-1))
    a₀ * D * g₁ = g₀ * A * a₁ ∧ Commute D g₀ ∧ Commute a₀ (g₀ * A) := by
  classical
  intro X Y q' Q πQ χ zx yx hz V₀ U R e u' hv hu hr he hN hS V hV B ρ support h0 hρ hB a
  subst hfree
  let L := (support ++ supp₀).dedup
  have hL : L.Nodup := List.nodup_dedup _
  have h0L : 0 ∉ L := fun h => (List.mem_append.mp (List.mem_dedup.mp h)).elim h0 hs₀
  have hs : supp₀ ⊆ L := fun i hi => List.mem_dedup.mpr (List.mem_append_right _ hi)
  have ne : ∀ i ∈ L, i ≠ 0 := fun i hi h => h0L (h ▸ hi)
  refine ⟨L, hL, h0L, fun i hi => List.mem_dedup.mpr (List.mem_append_left _ hi),
    B₁, B₀, c₁, c₀, r₁, r₀, hz L hL h0L hs, ?_⟩
  have key := bigJFixed_moving_exchange G hg hd gp L h0L u W₁ W₀ w₁ w₀ N S n s rW₁ rW₀ rN rS K
    (fun j i hi => hK j i (ne i hi)) (fun j i hi => tri j i (ne i hi))
    (fun i => stackFiniteLocallyFree_pullback a (B (-1) i))
    (fun i => stackFiniteLocallyFree_pullback a (B 0 i)) (ρ (-1)) (ρ 0)
    (fun i => stackFiniteLocallyFree_pullback_rank a _ _ (hρ (-1) i))
    (fun i => stackFiniteLocallyFree_pullback_rank a _ _ (hρ 0 i))
    (fun i hi => by
      obtain ⟨K', h₁, h₂, h₃, h₄, ⟨l⟩⟩ := bigJFixed_weight_pull hF.1 V hV i (fun l => B l i)
        (fun l => hB l i) a hg.1
      exact ⟨K', ⟨h₁, h₂, h₃ _, h₃ _, h₄ _, h₄ _⟩, ⟨l ≪≫ (link i (ne i hi)).some⟩⟩)
    V₀ U R e u' hv hu hr he (hN L hL h0L hs) (hS L hL h0L hs)
  rw [last₁, last₀, lw₁, lw₀] at key
  exact key

end HodgeAtoms
