module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.good_pair_quotient_smooth
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.FiniteTypeLocalAtSource

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "G(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The second projection from the mixed quotient has relative dimension
one more than the first representation dimension. -/
theorem roofProductSecondSmooth {v d v' d' : ℤ}
    (a : EdidinGrahamStablePair (K := ℂ) 1 v d) (b : EdidinGrahamStablePair (K := ℂ) 2 v' d')
    {W : Over S} (hw : LocallyOfFiniteType W.hom) :
    let U := a.pair.torsorObject.E
    let V := b.pair.torsorObject.E
    ∀ [ModObj (G(1)).X (U ⊗ V)] (w : U ⊗ V ⟶ W) [IsFppfGTorsor (G := (G(1)).X) w]
      (r : W ⟶ b.pair.quotient), snd U V ≫ b.pair.torsorObject.π = w ≫ r →
      SmoothOfRelativeDimension (a.pair.dimension + 1) r.left := by
  intro U V act w ht r hr
  let := a.pair.action
  let := b.pair.torsorObject.act
  have : SmoothOfRelativeDimension 1 (G(1)).X.hom :=
    splitTorusGroup_smoothOfRelativeDimension (k := ℂ) (r := 1)
  have : SmoothOfRelativeDimension 2 (G(2)).X.hom :=
    splitTorusGroup_smoothOfRelativeDimension (k := ℂ) (r := 2)
  have : SmoothOfRelativeDimension 1 w.left :=
    fppfTorsor_smoothOfRelativeDimension (G := (G(1)).X) w
  have : Surjective w.left := ht.isSurjective
  have : IsFppfGTorsor (G := (G(2)).X) b.pair.torsorObject.π := b.pair.torsorObject.isTorsor
  have : SmoothOfRelativeDimension 2 b.pair.torsorObject.π.left :=
    fppfTorsor_smoothOfRelativeDimension (G := (G(2)).X) b.pair.torsorObject.π
  have : SmoothOfRelativeDimension a.pair.dimension U.hom := by
    have := a.pair.isOpen
    let f := AffineSpace (ULift (Fin a.pair.dimension)) S ↘ S
    have : SmoothOfRelativeDimension a.pair.dimension f := AffineSpace.smoothOfRelativeDimension_fin _
    rw [show U.hom = _ from a.pair.openTorsor.eps.w.symm]
    have hcomp := smoothOfRelativeDimension_comp 0 a.pair.dimension a.pair.openTorsor.eps.left f
    rw [Nat.zero_add] at hcomp
    exact hcomp
  have : SmoothOfRelativeDimension a.pair.dimension (snd U V).left :=
    inferInstanceAs (SmoothOfRelativeDimension a.pair.dimension (Limits.pullback.snd U.hom V.hom))
  have : SmoothOfRelativeDimension (1 + (a.pair.dimension + 1)) (w.left ≫ r.left) := by
    have h : w.left ≫ r.left = (snd U V).left ≫ b.pair.torsorObject.π.left :=
      congrArg Over.Hom.left hr.symm
    rw [h, show 1 + (a.pair.dimension + 1) = a.pair.dimension + 2 by omega]
    exact smoothOfRelativeDimension_comp a.pair.dimension 2 _ _
  have := b.pair.finiteType
  have : IsLocallyNoetherian b.pair.quotient.left :=
    LocallyOfFiniteType.isLocallyNoetherian b.pair.quotient.hom
  have : LocallyOfFiniteType r.left :=
    Stacks.AlgebraicGeometry.LocallyOfFiniteType.of_comp (g := b.pair.quotient.hom)
      (by rw [r.w]; exact hw)
  have : LocallyOfFinitePresentation r.left := inferInstance
  exact SmoothOfRelativeDimension.of_comp_surjective (m := 1) w.left r.left

end HodgeAtoms.Stack
