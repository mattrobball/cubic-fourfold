module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.match_mark
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.label_fold
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_dilaton.step_comm

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack
open scoped Classical
set_option backward.isDefEq.respectTransparency false

/-- Transfer a surviving mark to the left virtual factor. -/
@[blueprint "HodgeAtoms.trrMatch_left"]
theorem trrMatch_left (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {W T P : StackOver (Spec (.of ℂ))}
    (hW : IsSeparatedDMFiniteType W) (hT : IsSeparatedDMFiniteType T)
    (hP : IsSeparatedDMFiniteType P) (i : StackOver.Hom W T) (g : StackOver.Hom P T)
    (d : ℕ) (hi : IsStackRegularClosedImmersionOfCodimension d i.left)
    (hQ : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i))
    (hM : IsSeparatedDMFiniteType (stableMapDMRealization Y n β))
    (p : StackOver.Hom (StackOver.twoFibreProduct g i) (stableMapDMRealization Y n β))
    (hp : IsProperMorphismDMStacks hQ hM p) (j : Fin n)
    (m : ℕ) (δ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {R : StackOver (Spec (.of ℂ))}
    (hX : IsSeparatedDMFiniteType (stableMapDMRealization Y m δ)) (hR : IsSeparatedDMFiniteType R)
    (x : StackOver.Hom P (stableMapDMRealization Y m δ)) (y : StackOver.Hom P R)
    (prod : IsTwoCartesian x.left y.left (stableMapDMRealization Y m δ).toBase R.toBase)
    (f : StackOver.Hom (StackOver.twoFibreProduct g i) (stableMapDMRealization Y m δ))
    (cell : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      ((StackOver.twoFibreProductFst g i).left.vcomp x.left) f.left))
    (t : Fin m)
    (e : Nonempty (rationalSectionPullbackTarget p.left hQ.1 hM.1
      (stableMapPsiPowerCotangentModule Y n β hM.1
        (chosenStableMapMarkedCotangentPresentation Y n β hM.1) j) ≅
      rationalSectionPullbackTarget f.left hQ.1 hX.1
        (stableMapPsiPowerCotangentModule Y m δ hX.1
          (chosenStableMapMarkedCotangentPresentation Y m δ hX.1) t)))
    (a b : ℤ) (α : rationalChowGroup (stableMapDMRealization Y m δ).X a)
    (γ : rationalChowGroup R.X b) :
    stableMapPsiPowerStep Y n β j
      (Pi.single (a + b - (d : ℤ)) (chowProperPushforward ℂ _ hQ hM p hp
        (refinedGysin hW hT hP i g d hi (a+b)
          ((bigJFixed_chow_product hX hR hP x y prod a b).exists.choose α γ)))) =
    Pi.single ((a-1) + b - (d : ℤ)) (chowProperPushforward ℂ _ hQ hM p hp
      (refinedGysin hW hT hP i g d hi _
        ((bigJFixed_chow_product hX hR hP x y prod (a-1) b).exists.choose
          (stableMapPsiPower Y m δ t 1 a α) γ))) := by
  let C := chosenStableMapMarkedCotangentPresentation Y m δ hX.1
  let A := stableMapPsiPowerCotangentModule Y m δ hX.1 C t
  have hA := stableMapPsiPowerCotangentModule_isInvertible Y m δ hX.1 C t
  refine @trrMatch_mark Y n β W T P hW hT hP i g d hi hQ hM p hp j _
    hX x.left f.left cell A hA e (a+b) ((a-1) + b) (by omega) _ _ ?_
  intro N hN iso
  have he := @trrProduct_cap_left ℂ _ _ _ P hX hR hP x y prod A hA N hN iso a b α γ
  rw [← firstChernChowOperation_stableMapPsiPowerCotangentModule Y m δ hX.1 C t]
  exact he

/-- Transfer a surviving mark to the right virtual factor. -/
@[blueprint "HodgeAtoms.trrMatch_right"]
theorem trrMatch_right (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {W T P : StackOver (Spec (.of ℂ))}
    (hW : IsSeparatedDMFiniteType W) (hT : IsSeparatedDMFiniteType T)
    (hP : IsSeparatedDMFiniteType P) (i : StackOver.Hom W T) (g : StackOver.Hom P T)
    (d : ℕ) (hi : IsStackRegularClosedImmersionOfCodimension d i.left)
    (hQ : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i))
    (hM : IsSeparatedDMFiniteType (stableMapDMRealization Y n β))
    (p : StackOver.Hom (StackOver.twoFibreProduct g i) (stableMapDMRealization Y n β))
    (hp : IsProperMorphismDMStacks hQ hM p) (j : Fin n)
    (m : ℕ) (δ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {X : StackOver (Spec (.of ℂ))}
    (hX : IsSeparatedDMFiniteType X) (hR : IsSeparatedDMFiniteType (stableMapDMRealization Y m δ))
    (x : StackOver.Hom P X) (y : StackOver.Hom P (stableMapDMRealization Y m δ))
    (prod : IsTwoCartesian x.left y.left X.toBase (stableMapDMRealization Y m δ).toBase)
    (f : StackOver.Hom (StackOver.twoFibreProduct g i) (stableMapDMRealization Y m δ))
    (cell : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      ((StackOver.twoFibreProductFst g i).left.vcomp y.left) f.left))
    (t : Fin m)
    (e : Nonempty (rationalSectionPullbackTarget p.left hQ.1 hM.1
      (stableMapPsiPowerCotangentModule Y n β hM.1
        (chosenStableMapMarkedCotangentPresentation Y n β hM.1) j) ≅
      rationalSectionPullbackTarget f.left hQ.1 hR.1
        (stableMapPsiPowerCotangentModule Y m δ hR.1
          (chosenStableMapMarkedCotangentPresentation Y m δ hR.1) t)))
    (a b : ℤ) (α : rationalChowGroup X.X a)
    (γ : rationalChowGroup (stableMapDMRealization Y m δ).X b) :
    stableMapPsiPowerStep Y n β j
      (Pi.single (a + b - (d : ℤ)) (chowProperPushforward ℂ _ hQ hM p hp
        (refinedGysin hW hT hP i g d hi (a+b)
          ((bigJFixed_chow_product hX hR hP x y prod a b).exists.choose α γ)))) =
    Pi.single (a + (b-1) - (d : ℤ)) (chowProperPushforward ℂ _ hQ hM p hp
      (refinedGysin hW hT hP i g d hi _
        ((bigJFixed_chow_product hX hR hP x y prod a (b-1)).exists.choose
          α (stableMapPsiPower Y m δ t 1 b γ)))) := by
  let C := chosenStableMapMarkedCotangentPresentation Y m δ hR.1
  let A := stableMapPsiPowerCotangentModule Y m δ hR.1 C t
  have hA := stableMapPsiPowerCotangentModule_isInvertible Y m δ hR.1 C t
  refine @trrMatch_mark Y n β W T P hW hT hP i g d hi hQ hM p hp j _
    hR y.left f.left cell A hA e (a+b) (a + (b-1)) (by omega) _ _ ?_
  intro N hN iso
  have he := @trrProduct_cap_right ℂ _ _ _ P hX hR hP x y prod A hA N hN iso a b α γ
  rw [← firstChernChowOperation_stableMapPsiPowerCotangentModule Y m δ hR.1 C t]
  exact he

end HodgeAtoms
