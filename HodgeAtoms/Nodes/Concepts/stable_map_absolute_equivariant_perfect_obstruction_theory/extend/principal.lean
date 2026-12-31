module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped AlgebraicGeometry Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms
universe u
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- The image on objects of the principal cover is exactly the tests on which
the structure map to the good-pair quotient lifts to the torsor. -/
theorem goodPairPrincipalProjection_image {k : Type u} [Field k] {r : ℕ} {v d : ℤ}
    {Q : StackOver (Spec (CommRingCat.of k))}
    (a : EdidinGrahamStablePair (K := k) r v d)
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))))
      (Over.mk (𝟙 (Spec (CommRingCat.of k))))))
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : (a.mixed q).X.toSchPseudofunctor.obj V) :
    (∃ y, ((a.principalProjection q).left.app V).toFunctor.obj y = x) ↔
    ∃ u : V.as.unop ⟶ a.pair.torsorObject.E.left,
      u ≫ a.pair.torsorObject.π.left =
        (((StackOver.twoFibreProductSnd q a.classifying).left.app V).toFunctor.obj x).down.as := by
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨y.snd.down.as, ?_⟩
    exact Discrete.eq_of_hom (X := Discrete.mk (y.snd.down.as ≫ a.pair.torsorObject.π.left))
      (Y := y.fst.snd.down) y.iso.inv
  · rintro ⟨u, hu⟩
    refine ⟨⟨x, ⟨⟨u⟩⟩, eqToIso ?_⟩, rfl⟩
    exact ULift.ext (Discrete.ext hu.symm)

end HodgeAtoms
