module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matching_lifted
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.match_chains
public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false
local notation "Base(" G ")" => StackOver.ofSlice (G).val (G).property.1 (G).property.2
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

set_option backward.isDefEq.respectTransparency false

local notation "Λ" => Localization (equivariantChowDenominators.{0} 1)
local notation "Cap(" X ")" => Module.End Λ (LocalizedEquivariantChow X)

/-- The pairing of a matched product can be checked on ordinary homogeneous
classes. Paired Chern operators from either factor then act through the same
pairing, including sums and ordered products with localized coefficients. -/
theorem bigJFixed_match_pairing {X B P W T : StackOver S}
    (hX : IsSeparatedDMFiniteType X) (hB : IsSeparatedDMFiniteType B)
    (hP : IsSeparatedDMFiniteType P) (x : StackOver.Hom P X) (y : StackOver.Hom P B)
    (prod : IsTwoCartesian x.left y.left X.toBase B.toBase)
    (hW : IsSeparatedDMFiniteType W) (hT : IsSeparatedDMFiniteType T)
    (ι : StackOver.Hom W T) (test : StackOver.Hom P T) (d : ℕ)
    (reg : IsStackRegularClosedImmersionOfCodimension d ι.left)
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
    let Q := StackOver.twoFibreProduct test ι
    let hQ := twoFibreProduct_dmFiniteType hW hT hP ι test
    let u := StackOver.twoFibreProductFst test ι
    let f : StackOver.Hom Q X := show Q.toOver ⟶ X.toOver from u ≫ x
    let g : StackOver.Hom Q B := show Q.toOver ⟶ B.toOver from u ≫ y
    ∀ (p : StackOver.Hom Q (Base(H))) (_hp : IsProperMorphismDMStacks hQ hH p),
    let Z := trivialEquivariantDMStack H hH 1
    let A := trivialEquivariantDMStack K hK 1
    let D := trivialEquivariantDMStack L hL 1
    let I := Σ i, rationalChowGroup X.X i
    let J := Σ j, rationalChowGroup B.X j
    let left := fun i : I => localizedHomogeneousChowClass A i.1
      (trivialEquivariantChowLift 1 K hK he i.1 (chowProperPushforward ℂ i.1 hX hK q hq i.2))
    let right := fun j : J => localizedHomogeneousChowClass D j.1
      (trivialEquivariantChowLift 1 L hL ht j.1 (chowProperPushforward ℂ j.1 hB hL r hr j.2))
    let matchLift := fun (i : I) (j : J) => localizedHomogeneousChowClass Z (i.1+j.1-d)
      (trivialEquivariantChowLift 1 H hH hd _ (chowProperPushforward ℂ _ hQ hH p _hp
        (refinedGysin hW hT hP ι test d reg (i.1+j.1)
          ((bigJFixed_chow_product hX hB hP x y prod i.1 j.1).exists.choose i.2 j.2))))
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
  intro Q hQ u f g p hp Z A D I J left right matchLift
  let s : Set (Cap(Z) × Cap(A)) := {a | ∀ i j, ∃ k,
    a.1 (matchLift i j) = matchLift k j ∧ a.2 (left i) = left k}
  let v : Set (Cap(Z) × Cap(D)) := {b | ∀ i j, ∃ k,
    b.1 (matchLift i j) = matchLift i k ∧ b.2 (right j) = right k}
  refine ⟨Algebra.adjoin Λ s, Algebra.adjoin Λ v, ?_, ?_, ?_⟩
  · intro E G n hE hG iso k
    apply Algebra.subset_adjoin
    intro i j
    exact bigJFixed_match_left_lift hX hB hP x y prod hW hT ι test d reg H K hH hK hd he
      q hq p hp E G n hE hG iso k i.1 j.1 i.2 j.2
  · intro E G n hE hG iso k
    apply Algebra.subset_adjoin
    intro i j
    exact bigJFixed_match_right_lift hX hB hP x y prod hW hT ι test d reg H L hH hL hd ht
      r hr p hp E G n hE hG iso k i.1 j.1 i.2 j.2
  · intro M _ _ t w h a ha b hb i j
    exact bigJFixed_match_chains matchLift left right s v (fun _ hs => hs) (fun _ hv => hv)
      a ha b hb t w h i j

end HodgeAtoms.Stack
