module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_truncated_mixed_obstruction_descent

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

variable {k : Type} [Field k] {r : ℕ} {v d : ℤ}

local notation "Sₖ" => Spec (CommRingCat.of k)
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "qMap" X:max => stackActionQuotientForget Tgrp (X).stack (X).action
local notation "uMap(" a ", " q ")" =>
  (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (StackOver.twoFibreProductSnd q (a).classifying).left
    (schemeStackMap (a).pair.torsorObject.π.left) :
      StackInGroupoids.Hom ((a).principalCover q).X (schemeStack (a).pair.torsorObject.E.left))

/-- Let a split torus `T` act on `X`, and let `a` be a good pair with torsor `E ⟶ Q`. A frame of the
principal cover `P` of the mixed space of `X` is a map `p : P ⟶ X` for which `P` is both the pullback
of the atlas `X ⟶ [X/T]` to the mixed space and the product of `X` and `E`, together with the
comparison of the overlap of `P` with the action groupoid given by the torsor translation. -/
@[blueprint "good_pair_torsor_frame"]
structure GoodPairTorsorFrame (X : AffineEquivariantDMStack k r)
    (act : DmStackGroupAction (G := (Tgrp).X) X.toStackOver.X X.toStackOver.toBase)
    (a : EdidinGrahamStablePair (K := k) r v d) where
  /-- The map to `X`. -/
  p : StackInGroupoids.Hom (a.principalCover (qMap X)).X X.toStackOver.X
  /-- The map to `X` agrees over the base with the map to the torsor. -/
  overBase : (p ≫ X.toStackOver.toBase :
      (a.principalCover (qMap X)).X.toSchPseudofunctor ⟶ (schemeStack Sₖ).toSchPseudofunctor) ≅
    uMap(a, qMap X) ≫ schemeStackMap a.pair.torsorObject.E.hom
  /-- The principal cover is a Deligne-Mumford stack. -/
  isDM : IsDeligneMumford (a.principalCover (qMap X)).X
  /-- The comparison of the overlap with the action groupoid. -/
  overlap : DmTorsorActionOverlap (a.principalProjection (qMap X)).left p act
  cartesian_atlas : IsTwoCartesian (a.principalProjection (qMap X)).left p
    (a.toQuotient (qMap X)).left (stackActionQuotientAtlasMap Tgrp X.stack X.action).left
  cartesian_torsor : IsTwoCartesian p uMap(a, qMap X) X.toStackOver.toBase
    (schemeStackMap a.pair.torsorObject.E.hom)
  transition_eq : overlap.transition =
    (a.cechActionTransition (qMap X) X.toStackOver p overBase).val

end HodgeAtoms
