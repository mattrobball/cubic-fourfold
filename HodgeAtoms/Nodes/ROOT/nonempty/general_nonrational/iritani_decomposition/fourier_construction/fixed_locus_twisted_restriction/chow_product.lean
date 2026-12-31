module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bilinear
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.triple_map
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- The rational exterior product on a stack product over a field.
On either integral generator it is flat pullback to the product with the
generator followed by proper pushforward to the ambient product. -/
theorem bigJFixed_chow_product {K : Type} [Field K]
    {X Y P : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (hP : IsSeparatedDMFiniteType P)
    (x : StackOver.Hom P X) (y : StackOver.Hom P Y)
    (prod : IsTwoCartesian x.left y.left X.toBase Y.toBase) (a b : ℤ) :
    ∃! F : rationalChowGroup X.X a →ₗ[ℚ] rationalChowGroup Y.X b →ₗ[ℚ] rationalChowGroup P.X (a+b),
      (∀ (I : IntegralClosedSubstack X) (ha : I.dimension = WithBot.some (a.toNat : ℕ∞) ∧ 0 ≤ a),
        let R := StackOver.twoFibreProduct x (I.W.inclusionOver X)
        let r := StackOver.twoFibreProductFst x (I.W.inclusionOver X)
        let f : StackOver.Hom R Y := show R.toOver ⟶ Y.toOver from r ≫ y
        ∀ (hR : IsSeparatedDMFiniteType R) (hr : IsProperMorphismDMStacks hR hP r)
          (hf : IsFlatMorphismDMStacks f.left) (hd : IsPureRelativeDimensionDMStacks f.left a.toNat),
          F (closedSubstackFundamentalChowClass X hX I.W a) =
            (chowProperPushforward K (a+b) hR hP r hr).comp
              ((rationalChowReindex (show b + (a.toNat : ℤ) = a+b by omega)).comp
                (rationalChowFlatPullback hR hY f hf a.toNat hd b))) ∧
      (∀ (J : IntegralClosedSubstack Y) (hb : J.dimension = WithBot.some (b.toNat : ℕ∞) ∧ 0 ≤ b),
        let S := StackOver.twoFibreProduct y (J.W.inclusionOver Y)
        let s := StackOver.twoFibreProductFst y (J.W.inclusionOver Y)
        let g : StackOver.Hom S X := show S.toOver ⟶ X.toOver from s ≫ x
        ∀ (hS : IsSeparatedDMFiniteType S) (hs : IsProperMorphismDMStacks hS hP s)
          (hg : IsFlatMorphismDMStacks g.left) (he : IsPureRelativeDimensionDMStacks g.left b.toNat),
          F.flip (closedSubstackFundamentalChowClass Y hY J.W b) =
            (chowProperPushforward K (a+b) hS hP s hs).comp
              ((rationalChowReindex (show a + (b.toNat : ℤ) = a+b by omega)).comp
                (rationalChowFlatPullback hS hX g hg b.toNat he a))) := by
  let A := {I : IntegralClosedSubstack X // I.dimension = WithBot.some (a.toNat : ℕ∞) ∧ 0 ≤ a}
  let B := {J : IntegralClosedSubstack Y // J.dimension = WithBot.some (b.toNat : ℕ∞) ∧ 0 ≤ b}
  let i := fun I : A => I.1.W.inclusionOver X
  let j := fun J : B => J.1.W.inclusionOver Y
  let r := fun I : A => StackOver.twoFibreProductFst x (i I)
  let s := fun J : B => StackOver.twoFibreProductFst y (j J)
  let f := fun I : A => (show (StackOver.twoFibreProduct x (i I)).toOver ⟶ Y.toOver from r I ≫ y)
  let g := fun J : B => (show (StackOver.twoFibreProduct y (j J)).toOver ⟶ X.toOver from s J ≫ x)
  have ha (I : A) : b + (a.toNat : ℤ) = a+b := by have := I.2.2; omega
  have hb (J : B) : a + (b.toNat : ℤ) = a+b := by have := J.2.2; omega
  choose hI hi hR left using fun I : A => bigJFixed_product_generator hX hP x y prod I.1 a I.2
  choose hJ hj hS right using fun J : B =>
    bigJFixed_product_generator hY hP y x (isTwoCartesian_swap prod) J.1 b J.2
  let L := fun I : A => (chowProperPushforward K (a+b) (hR I) hP (r I) (left I).1).comp
    ((rationalChowReindex (ha I)).comp (rationalChowFlatPullback (hR I) hY (f I)
      (left I).2.1 a.toNat (left I).2.2.1 b))
  let R := fun J : B => (chowProperPushforward K (a+b) (hS J) hP (s J) (right J).1).comp
    ((rationalChowReindex (hb J)).comp (rationalChowFlatPullback (hS J) hX (g J)
      (right J).2.1 b.toNat (right J).2.2.1 a))
  have pair (I : A) (J : B) : L I (closedSubstackFundamentalChowClass Y hY J.1.W b) =
      R J (closedSubstackFundamentalChowClass X hX I.1.W a) := by
    rw [← (right J).2.2.2, ← (left I).2.2.2]
    exact bigJFixed_product_pair hX hY hP x y (hI I) (hJ J) (i I) (hi I) (j J) (hj J)
      (hR I) (hS J) (r I) (left I).1 (s J) (right J).1
      (StackOver.twoFibreProductSnd x (i I)) (StackOver.twoFibreProductSnd y (j J))
      (isTwoCartesian_snd_fst x.left (i I).left) (isTwoCartesian_snd_fst y.left (j J).left)
      (ha I) (hb J) (left I).2.1 (left I).2.2.1 (right J).2.1 (right J).2.2.1
  obtain ⟨F, ⟨fl, fr⟩, uniq⟩ := bigJFixed_bilinear hX hY a b L R pair
  refine ⟨F, ⟨?_, ?_⟩, ?_⟩
  · intro I h _ _ _ _ _ _ _
    exact fl ⟨I,h⟩
  · intro J h _ _ _ _ _ _ _
    exact fr ⟨J,h⟩
  · intro G hG
    apply uniq
    exact ⟨fun I => hG.1 I.1 I.2 (hR I) (left I).1 (left I).2.1 (left I).2.2.1,
      fun J => hG.2 J.1 J.2 (hS J) (right J).1 (right J).2.1 (right J).2.2.1⟩

end HodgeAtoms
