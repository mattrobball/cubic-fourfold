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

/-- The second projection from the mixed quotient is smooth. Its relative dimension is the first
representation dimension plus the difference of the two torus ranks. -/
theorem roofProductSecondSmooth_rank {m n s : ℕ} {v d v' d' : ℤ}
    (a : EdidinGrahamStablePair (K := ℂ) m v d) (b : EdidinGrahamStablePair (K := ℂ) n v' d')
    {W : Over S} (hw : LocallyOfFiniteType W.hom)
    (hs : m + s = a.pair.dimension + n) :
    let U := a.pair.torsorObject.E
    let V := b.pair.torsorObject.E
    ∀ {P : Over S} [ModObj (G(m)).X P] (e : P ≅ U ⊗ V) (w : P ⟶ W) [IsFppfGTorsor (G := (G(m)).X) w]
      (r : W ⟶ b.pair.quotient), (e.hom ≫ snd U V) ≫ b.pair.torsorObject.π = w ≫ r →
      SmoothOfRelativeDimension s r.left := by
  intro U V P act e w ht r hr
  let := a.pair.action
  let := b.pair.torsorObject.act
  have : SmoothOfRelativeDimension m (G(m)).X.hom :=
    splitTorusGroup_smoothOfRelativeDimension (k := ℂ) (r := m)
  have : SmoothOfRelativeDimension n (G(n)).X.hom :=
    splitTorusGroup_smoothOfRelativeDimension (k := ℂ) (r := n)
  have : SmoothOfRelativeDimension m w.left :=
    fppfTorsor_smoothOfRelativeDimension (G := (G(m)).X) w
  have : Surjective w.left := ht.isSurjective
  have : IsFppfGTorsor (G := (G(n)).X) b.pair.torsorObject.π := b.pair.torsorObject.isTorsor
  have : SmoothOfRelativeDimension n b.pair.torsorObject.π.left :=
    fppfTorsor_smoothOfRelativeDimension (G := (G(n)).X) b.pair.torsorObject.π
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
  have : SmoothOfRelativeDimension (m + s) (w.left ≫ r.left) := by
    have h : w.left ≫ r.left = e.hom.left ≫ ((snd U V).left ≫ b.pair.torsorObject.π.left) :=
      (congrArg Over.Hom.left hr.symm).trans (Category.assoc _ _ _)
    rw [h, hs]
    have h₂ := smoothOfRelativeDimension_comp a.pair.dimension n (snd U V).left
      b.pair.torsorObject.π.left
    have h₁ := smoothOfRelativeDimension_comp 0 (a.pair.dimension + n) e.hom.left
      ((snd U V).left ≫ b.pair.torsorObject.π.left)
    rw [Nat.zero_add] at h₁
    exact h₁
  have := b.pair.finiteType
  have : IsLocallyNoetherian b.pair.quotient.left :=
    LocallyOfFiniteType.isLocallyNoetherian b.pair.quotient.hom
  have : LocallyOfFiniteType r.left :=
    Stacks.AlgebraicGeometry.LocallyOfFiniteType.of_comp (g := b.pair.quotient.hom)
      (by rw [r.w]; exact hw)
  have : LocallyOfFinitePresentation r.left := inferInstance
  exact SmoothOfRelativeDimension.of_comp_surjective (m := m) w.left r.left

end HodgeAtoms.Stack
