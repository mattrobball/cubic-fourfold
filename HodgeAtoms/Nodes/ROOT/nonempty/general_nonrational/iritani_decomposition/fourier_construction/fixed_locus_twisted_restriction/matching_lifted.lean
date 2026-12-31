module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.localized_cap_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matching_cap
public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false
local notation "Base(" G ")" => StackOver.ofSlice (G).val (G).property.1 (G).property.2
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

set_option backward.isDefEq.respectTransparency false

/-- A localized Chern generator from the left factor acts on both
the lifted matching product and the factor through the same new Chow class. -/
theorem bigJFixed_match_left_lift {X B P W T : StackOver S}
    (hX : IsSeparatedDMFiniteType X) (hB : IsSeparatedDMFiniteType B)
    (hP : IsSeparatedDMFiniteType P) (x : StackOver.Hom P X) (y : StackOver.Hom P B)
    (prod : IsTwoCartesian x.left y.left X.toBase B.toBase)
    (hW : IsSeparatedDMFiniteType W) (hT : IsSeparatedDMFiniteType T)
    (ι : StackOver.Hom W T) (test : StackOver.Hom P T) (d : ℕ)
    (reg : IsStackRegularClosedImmersionOfCodimension d ι.left)
    (H K : FppfSliceStack S) (hH : IsSeparatedDMFiniteType (Base(H)))
    (hK : IsSeparatedDMFiniteType (Base(K)))
    {desc : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) H H
      (trivialCoherentAction (yonedaGrp.obj Tgrp) H.val) (𝟙 _) desc)
    {desc' : _} (hd' : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) K K
      (trivialCoherentAction (yonedaGrp.obj Tgrp) K.val) (𝟙 _) desc')
    (q : StackOver.Hom X (Base(K))) (hq : IsProperMorphismDMStacks hX hK q) :
    let Q := StackOver.twoFibreProduct test ι
    let hQ := twoFibreProduct_dmFiniteType hW hT hP ι test
    let u := StackOver.twoFibreProductFst test ι
    let f : StackOver.Hom Q X := show Q.toOver ⟶ X.toOver from u ≫ x
    ∀ (p : StackOver.Hom Q (Base(H))) (hp : IsProperMorphismDMStacks hQ hH p)
      (E : StackFiniteLocallyFreeModule (Base(H)).X)
      (G : StackFiniteLocallyFreeModule (Base(K)).X)
      (r : ℕ) (_hr : ∀ z t, (E.pullback z).rank t = r) (_hg : ∀ z t, (G.pullback z).rank t = r),
    let U := stackFiniteLocallyFree_pullback q.left G
    ∀ (_iso : stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left E) ≅
        stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback f.left U))
      (k : ℕ) (a b : ℤ) (α : rationalChowGroup X.X a) (η : rationalChowGroup B.X b),
    let lift := fun n (c : rationalChowGroup Q.X n) =>
      localizedHomogeneousChowClass (trivialEquivariantDMStack H hH 1) n
        (trivialEquivariantChowLift 1 H hH hd n (chowProperPushforward ℂ n hQ hH p hp c))
    let fac := fun n (c : rationalChowGroup X.X n) =>
      localizedHomogeneousChowClass (trivialEquivariantDMStack K hK 1) n
        (trivialEquivariantChowLift 1 K hK hd' n (chowProperPushforward ℂ n hX hK q hq c))
    let M := fun i j ξ ζ => lift (i+j-d) (refinedGysin hW hT hP ι test d reg (i+j)
      ((bigJFixed_chow_product hX hB hP x y prod i j).exists.choose ξ ζ))
    ∃ j : Σ i, rationalChowGroup X.X i,
      localizedEquivariantChernCap (trivialEquivariantDMStack H hH 1)
        (stackFiniteLocallyFree_pullback (trivialActionQuotientProjection Tgrp H desc hd).left E)
        k (M a b α η) = M j.1 b j.2 η ∧
      localizedEquivariantChernCap (trivialEquivariantDMStack K hK 1)
        (stackFiniteLocallyFree_pullback (trivialActionQuotientProjection Tgrp K desc' hd').left G)
        k (fac a α) = fac j.1 j.2 := by
  intro Q hQ u f p hp E G r hr hg U iso k a b α η lift fac M
  have hU := stackFiniteLocallyFree_pullback_rank q.left G r hg
  refine ⟨⟨a-k, chernOperationsDMStacks X hX U r hU k _ α⟩, ?_, ?_⟩
  · exact bigJFixed_localized_cap_lift H hH hd hQ p hp E
      (stackFiniteLocallyFree_pullback f.left U) r hr
      (stackFiniteLocallyFree_pullback_rank f.left U r hU) iso k
      (show a + b - d - k = a - k + b - d by omega) _ _
      (bigJFixed_match_cap_left hX hB hP x y prod hW hT ι test d reg a b α η k U r hU)
  · exact bigJFixed_localized_cap_lift K hK hd' hX q hq G U r hg hU (Iso.refl _) k
      rfl α _ rfl

/-- A localized Chern generator from the right factor acts on both
the lifted matching product and the factor through the same new Chow class. -/
theorem bigJFixed_match_right_lift {X B P W T : StackOver S}
    (hX : IsSeparatedDMFiniteType X) (hB : IsSeparatedDMFiniteType B)
    (hP : IsSeparatedDMFiniteType P) (x : StackOver.Hom P X) (y : StackOver.Hom P B)
    (prod : IsTwoCartesian x.left y.left X.toBase B.toBase)
    (hW : IsSeparatedDMFiniteType W) (hT : IsSeparatedDMFiniteType T)
    (ι : StackOver.Hom W T) (test : StackOver.Hom P T) (d : ℕ)
    (reg : IsStackRegularClosedImmersionOfCodimension d ι.left)
    (H K : FppfSliceStack S) (hH : IsSeparatedDMFiniteType (Base(H)))
    (hK : IsSeparatedDMFiniteType (Base(K)))
    {desc : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) H H
      (trivialCoherentAction (yonedaGrp.obj Tgrp) H.val) (𝟙 _) desc)
    {desc' : _} (hd' : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) K K
      (trivialCoherentAction (yonedaGrp.obj Tgrp) K.val) (𝟙 _) desc')
    (q : StackOver.Hom B (Base(K))) (hq : IsProperMorphismDMStacks hB hK q) :
    let Q := StackOver.twoFibreProduct test ι
    let hQ := twoFibreProduct_dmFiniteType hW hT hP ι test
    let u := StackOver.twoFibreProductFst test ι
    let f : StackOver.Hom Q B := show Q.toOver ⟶ B.toOver from u ≫ y
    ∀ (p : StackOver.Hom Q (Base(H))) (hp : IsProperMorphismDMStacks hQ hH p)
      (E : StackFiniteLocallyFreeModule (Base(H)).X)
      (G : StackFiniteLocallyFreeModule (Base(K)).X)
      (r : ℕ) (_hr : ∀ z t, (E.pullback z).rank t = r) (_hg : ∀ z t, (G.pullback z).rank t = r),
    let U := stackFiniteLocallyFree_pullback q.left G
    ∀ (_iso : stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left E) ≅
        stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback f.left U))
      (k : ℕ) (a b : ℤ) (α : rationalChowGroup X.X a) (η : rationalChowGroup B.X b),
    let lift := fun n (c : rationalChowGroup Q.X n) =>
      localizedHomogeneousChowClass (trivialEquivariantDMStack H hH 1) n
        (trivialEquivariantChowLift 1 H hH hd n (chowProperPushforward ℂ n hQ hH p hp c))
    let fac := fun n (c : rationalChowGroup B.X n) =>
      localizedHomogeneousChowClass (trivialEquivariantDMStack K hK 1) n
        (trivialEquivariantChowLift 1 K hK hd' n (chowProperPushforward ℂ n hB hK q hq c))
    let M := fun i j ξ ζ => lift (i+j-d) (refinedGysin hW hT hP ι test d reg (i+j)
      ((bigJFixed_chow_product hX hB hP x y prod i j).exists.choose ξ ζ))
    ∃ j : Σ i, rationalChowGroup B.X i,
      localizedEquivariantChernCap (trivialEquivariantDMStack H hH 1)
        (stackFiniteLocallyFree_pullback (trivialActionQuotientProjection Tgrp H desc hd).left E)
        k (M a b α η) = M a j.1 α j.2 ∧
      localizedEquivariantChernCap (trivialEquivariantDMStack K hK 1)
        (stackFiniteLocallyFree_pullback (trivialActionQuotientProjection Tgrp K desc' hd').left G)
        k (fac b η) = fac j.1 j.2 := by
  intro Q hQ u f p hp E G r hr hg U iso k a b α η lift fac M
  have hU := stackFiniteLocallyFree_pullback_rank q.left G r hg
  refine ⟨⟨b-k, chernOperationsDMStacks B hB U r hU k _ η⟩, ?_, ?_⟩
  · exact bigJFixed_localized_cap_lift H hH hd hQ p hp E
      (stackFiniteLocallyFree_pullback f.left U) r hr
      (stackFiniteLocallyFree_pullback_rank f.left U r hU) iso k
      (show a + b - d - k = a + (b - k) - d by omega) _ _
      (bigJFixed_match_cap_right hX hB hP x y prod hW hT ι test d reg a b α η k U r hU)
  · exact bigJFixed_localized_cap_lift K hK hd' hB q hq G U r hg hU (Iso.refl _) k
      rfl η _ rfl

end HodgeAtoms.Stack
