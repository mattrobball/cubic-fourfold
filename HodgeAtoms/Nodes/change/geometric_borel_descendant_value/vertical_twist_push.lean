module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.torus_chow
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.def.chow.eg_pair_pullbacks_bijective.fiberwise_equiv_flat_zero

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GT(" m ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin m))

set_option backward.isDefEq.respectTransparency false

/-- Proper pushforward along a vertical twist of the two-fibre product over a split
torus of rank one or two is the identity on rational Chow classes. -/
theorem verticalTwistPush (m : ℕ) (hm : m = 1 ∨ m = 2)
    {Q B : StackOver S}
    (q : StackOver.Hom Q (quotientStackOver (GT(m)).X (Over.mk (𝟙 S))))
    (c : StackOver.Hom B (quotientStackOver (GT(m)).X (Over.mk (𝟙 S))))
    (hM : IsSeparatedDMFiniteType (StackOver.twoFibreProduct q c))
    (τ : StackOver.Hom (StackOver.twoFibreProduct q c) (StackOver.twoFibreProduct q c))
    (hb : τ.left.vcomp (StackOver.twoFibreProductSnd q c).left =
      (StackOver.twoFibreProductSnd q c).left)
    (hq : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (StackOver.twoFibreProduct q c).X.toSchPseudofunctor) (G := Q.X.toSchPseudofunctor))
        (τ.left.vcomp (StackOver.twoFibreProductFst q c).left)
        (StackOver.twoFibreProductFst q c).left))
    (heq : τ.left.IsFiberwiseEquiv)
    (hp : IsProperMorphismDMStacks hM hM τ)
    (k : ℤ) (z : rationalChowGroup (StackOver.twoFibreProduct q c).X k) :
    chowProperPushforward ℂ k hM hM τ hp z = z := by
  have hgrp : IsGroupoidValued (StackOver.twoFibreProduct q c).X.toSchPseudofunctor :=
    fun T => (StackOver.twoFibreProduct q c).X.isGroupoid T
  have heqApp : ∀ b : Schemeᵒᵖ, (τ.left.app ⟨b⟩).toFunctor.IsEquivalence :=
    fun b => (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff
      τ.left).mp heq b.unop
  obtain ⟨flat, pure⟩ :=
    (fiberwiseEquiv_spaceRep_and_flatZero hgrp hgrp τ.left heqApp).2.2
  have proof := chowProperPushforward_flatPullback_of_equiv hM hM τ heq hp flat pure k z
  rw [mixedProjectionTwist_chowLowRank m hm q c hM τ hb hq heq flat pure k z] at proof
  exact proof

end HodgeAtoms.Stack
