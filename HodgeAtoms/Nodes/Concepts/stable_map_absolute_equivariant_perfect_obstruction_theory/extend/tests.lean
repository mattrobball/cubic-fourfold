module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.extend.liftable
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.extend.principal
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.zariskiSections_of_splitTorusTorsor
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_lift_of_fully_faithful

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped AlgebraicGeometry Bicategory MonObj Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map)

namespace HodgeAtoms
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- The principal projection factors through a fully faithful Zariski
locally covering inclusion. Its total category has precisely the image
objects needed to extend a diagram on principal tests. -/
theorem principalCoverLiftableTests {r : ℕ} {v d : ℤ}
    {Q : StackOver (Spec (CommRingCat.of ℂ))}
    (a : EdidinGrahamStablePair (K := ℂ) r v d)
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))))
      (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))))) :
    let C := (a.principalCover q).X.toSchPseudofunctor
    let G := (a.mixed q).X.toSchPseudofunctor
    let z := (a.principalProjection q).left
    ∃ (A : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0,1}) (i : A ⟶ G) (p : C ⟶ A),
      Nonempty (p ≫ i ≅ z) ∧ i.IsLocallyEssSurj Scheme.zariskiTopology ∧
      Nonempty (∀ V, (i.app V).toFunctor.FullyFaithful) ∧
      ∀ x, (map z).essImage ((map i).obj x) := by
  intro C G z
  obtain ⟨P, hP, hp, hloc⟩ := liftableSchemeTests a.pair.torsorObject.π.left
    (zariskiSections_of_splitTorusTorsor r v d a)
    (StackOver.twoFibreProductSnd q a.classifying).left
  have hff : ∀ V, (P.ι.app V).toFunctor.FullyFaithful := fun V => (P.prop V).fullyFaithfulι
  have hx (V) (x : G.obj V) :
      P.prop V x ↔ ∃ y, (z.app V).toFunctor.obj y = x :=
    (hp V x).trans (goodPairPrincipalProjection_image a q V x).symm
  have him : ∀ V (y : C.obj V), (P.ι.app V).toFunctor.essImage ((z.app V).toFunctor.obj y) :=
    fun V y => ⟨⟨_, (hx V _).mpr ⟨y, rfl⟩⟩, ⟨Iso.refl _⟩⟩
  obtain ⟨p, j⟩ := exists_strongTrans_lift_of_fullyFaithful z P.ι hff him
  refine ⟨P.fullsubcategory, P.ι, p, j, hloc, ⟨hff⟩, ?_⟩
  intro x
  obtain ⟨y, hy⟩ := (hx _ _).mp x.fiber.property
  refine ⟨⟨x.base, y⟩, ⟨eqToIso ?_⟩⟩
  exact congrArg (fun w => (⟨x.base, w⟩ : G.CoGrothendieck)) hy

end HodgeAtoms
