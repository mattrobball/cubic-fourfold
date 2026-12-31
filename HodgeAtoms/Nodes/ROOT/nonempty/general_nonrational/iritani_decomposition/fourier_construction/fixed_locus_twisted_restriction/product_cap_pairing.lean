module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matching_pairing
import HodgeAtoms.Nodes.«def».qrr_flow.grr.match_product
public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false
local notation "Base(" G ")" => StackOver.ofSlice (G).val (G).property.1 (G).property.2
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))


local notation "Λ" => Localization (equivariantChowDenominators.{0} 1)
local notation "Cap(" X ")" => Module.End Λ (LocalizedEquivariantChow X)

/-- Chern operators compatible with either projection respect every bilinear
evaluation of the lifted exterior product. -/
theorem bigJFixed_product_cap_pairing {X B P : StackOver S}
    (hX : IsSeparatedDMFiniteType X) (hB : IsSeparatedDMFiniteType B)
    (hP : IsSeparatedDMFiniteType P) (x : StackOver.Hom P X) (y : StackOver.Hom P B)
    (prod : IsTwoCartesian x.left y.left X.toBase B.toBase)
    (H K L : FppfSliceStack S) (hH : IsSeparatedDMFiniteType (Base(H)))
    (hK : IsSeparatedDMFiniteType (Base(K))) (hL : IsSeparatedDMFiniteType (Base(L)))
    {δ : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) H H
      (trivialCoherentAction (yonedaGrp.obj Tgrp) H.val) (𝟙 _) δ)
    {descK : _} (he : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) K K
      (trivialCoherentAction (yonedaGrp.obj Tgrp) K.val) (𝟙 _) descK)
    {θ : _} (ht : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) L L
      (trivialCoherentAction (yonedaGrp.obj Tgrp) L.val) (𝟙 _) θ)
    (q : StackOver.Hom X (Base(K))) (hq : IsProperMorphismDMStacks hX hK q)
    (r : StackOver.Hom B (Base(L))) (hr : IsProperMorphismDMStacks hB hL r) :
    let f := x
    let g := y
    ∀ (p : StackOver.Hom P (Base(H))) (_hp : IsProperMorphismDMStacks hP hH p),
    let Z := trivialEquivariantDMStack H hH 1
    let A := trivialEquivariantDMStack K hK 1
    let D := trivialEquivariantDMStack L hL 1
    let I := Σ i, rationalChowGroup X.X i
    let J := Σ j, rationalChowGroup B.X j
    let left := fun i : I => localizedHomogeneousChowClass A i.1
      (trivialEquivariantChowLift 1 K hK he i.1 (chowProperPushforward ℂ i.1 hX hK q hq i.2))
    let right := fun j : J => localizedHomogeneousChowClass D j.1
      (trivialEquivariantChowLift 1 L hL ht j.1 (chowProperPushforward ℂ j.1 hB hL r hr j.2))
    let matchLift := fun (i : I) (j : J) => localizedHomogeneousChowClass Z (i.1+j.1)
      (trivialEquivariantChowLift 1 H hH hd _ (chowProperPushforward ℂ _ hP hH p _hp
          ((bigJFixed_chow_product hX hB hP x y prod i.1 j.1).exists.choose i.2 j.2)))
    ∃ (U : Subalgebra Λ (Cap(Z) × Cap(A))) (V : Subalgebra Λ (Cap(Z) × Cap(D))),
      (∀ (E : StackFiniteLocallyFreeModule (Base(H)).X) (G : StackFiniteLocallyFreeModule (Base(K)).X)
        (n : ℕ), (∀ o t, (E.pullback o).rank t = n) → (∀ o t, (G.pullback o).rank t = n) →
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left E) ≅
          stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback f.left
            (stackFiniteLocallyFree_pullback q.left G))) → ∀ k : ℕ,
        (localizedEquivariantChernCap Z (stackFiniteLocallyFree_pullback
            (trivialActionQuotientProjection Tgrp H δ hd).left E) k,
         localizedEquivariantChernCap A (stackFiniteLocallyFree_pullback
            (trivialActionQuotientProjection Tgrp K descK he).left G) k) ∈ U) ∧
      (∀ (E : StackFiniteLocallyFreeModule (Base(H)).X) (G : StackFiniteLocallyFreeModule (Base(L)).X)
        (n : ℕ), (∀ o t, (E.pullback o).rank t = n) → (∀ o t, (G.pullback o).rank t = n) →
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left E) ≅
          stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g.left
            (stackFiniteLocallyFree_pullback r.left G))) → ∀ k : ℕ,
        (localizedEquivariantChernCap Z (stackFiniteLocallyFree_pullback
            (trivialActionQuotientProjection Tgrp H δ hd).left E) k,
         localizedEquivariantChernCap D (stackFiniteLocallyFree_pullback
            (trivialActionQuotientProjection Tgrp L θ ht).left G) k) ∈ V) ∧
      ∀ {M : Type*} [AddCommGroup M] [Module Λ M]
        (t : LocalizedEquivariantChow Z →ₗ[Λ] M)
        (w : LocalizedEquivariantChow A →ₗ[Λ] LocalizedEquivariantChow D →ₗ[Λ] M),
        (∀ i j, t (matchLift i j) = w (left i) (right j)) →
        ∀ a ∈ U, ∀ b ∈ V, ∀ i j,
          t (a.1 (b.1 (matchLift i j))) = w (a.2 (left i)) (b.2 (right j)) := by
  intro f g p hp Z A D I J left right matchLift
  let s : Set (Cap(Z) × Cap(A)) := {a | ∀ i j, ∃ k,
    a.1 (matchLift i j) = matchLift k j ∧ a.2 (left i) = left k}
  let v : Set (Cap(Z) × Cap(D)) := {b | ∀ i j, ∃ k,
    b.1 (matchLift i j) = matchLift i k ∧ b.2 (right j) = right k}
  refine ⟨Algebra.adjoin Λ s, Algebra.adjoin Λ v, ?_, ?_, ?_⟩
  · intro E G n hE hG iso k
    apply Algebra.subset_adjoin
    intro i j
    let W := stackFiniteLocallyFree_pullback q.left G
    have hw := stackFiniteLocallyFree_pullback_rank q.left G n hG
    refine ⟨⟨i.1-k, chernOperationsDMStacks X hX W n hw k _ i.2⟩, ?_, ?_⟩
    · exact bigJFixed_localized_cap_lift H hH hd hP p hp E
        (stackFiniteLocallyFree_pullback x.left W) n hE
        (stackFiniteLocallyFree_pullback_rank x.left W n hw) iso k
        (show i.1 + j.1 - k = i.1 - k + j.1 by omega) _ _
        (qrrProductChernLeft hX hB hP x y prod i.1 j.1 i.2 j.2 k W n hw)
    · exact bigJFixed_localized_cap_lift K hK he hX q hq G W n hG hw (Iso.refl _) k
        rfl i.2 _ rfl
  · intro E G n hE hG iso k
    apply Algebra.subset_adjoin
    intro i j
    let W := stackFiniteLocallyFree_pullback r.left G
    have hw := stackFiniteLocallyFree_pullback_rank r.left G n hG
    refine ⟨⟨j.1-k, chernOperationsDMStacks B hB W n hw k _ j.2⟩, ?_, ?_⟩
    · exact bigJFixed_localized_cap_lift H hH hd hP p hp E
        (stackFiniteLocallyFree_pullback y.left W) n hE
        (stackFiniteLocallyFree_pullback_rank y.left W n hw) iso k
        (show i.1 + j.1 - k = i.1 + (j.1 - k) by omega) _ _
        (qrrProductChernRight hX hB hP x y prod i.1 j.1 i.2 j.2 k W n hw)
    · exact bigJFixed_localized_cap_lift L hL ht hB r hr G W n hG hw (Iso.refl _) k
        rfl j.2 _ rfl
  · intro M _ _ t w h a ha b hb i j
    exact bigJFixed_match_chains matchLift left right s v (fun _ hs => hs) (fun _ hv => hv)
      a ha b hb t w h i j

end HodgeAtoms.Stack
