module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.extend.liftable
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.extend.principal
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.zariskiSections_of_splitTorusTorsor

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped AlgebraicGeometry Bicategory MonObj Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map)

namespace HodgeAtoms
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
open CategoryTheory.Limits Opposite

/-- A map from the mixed space to the good-pair quotient is the
canonical projection if on principal tests it is the quotient of
the chosen torsor coordinate. -/
theorem goodPairPrincipalProjection_scheme_ext {r : ℕ} {v d : ℤ}
    {Q : StackOver (Spec (CommRingCat.of ℂ))}
    (a : EdidinGrahamStablePair (K := ℂ) r v d)
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))))
      (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))))) :
    let C := (a.principalCover q).X.toSchPseudofunctor
    let G := (a.mixed q).X.toSchPseudofunctor
    let z := (a.principalProjection q).left
    let B := a.pair.quotient.left
    let bm := (StackOver.twoFibreProductSnd q a.classifying).left
    ∀ b : G ⟶ (schemeStack B).toSchPseudofunctor,
      (∀ x : C.CoGrothendieck, ((b.app ⟨op x.base⟩).toFunctor.obj ((map z).obj x).fiber).down.as =
        x.fiber.snd.down.as ≫ a.pair.torsorObject.π.left) → Nonempty (b ≅ bm) := by
  intro C G z B bm b hb
  have nat (l : G ⟶ (schemeStack B).toSchPseudofunctor)
      {U V : Scheme.{0}} (f : U ⟶ V) (x : G.obj ⟨op V⟩) :
      ((l.app ⟨op U⟩).toFunctor.obj ((G.map f.op.toLoc).toFunctor.obj x)).down.as =
        f ≫ ((l.app ⟨op V⟩).toFunctor.obj x).down.as := by
    exact Discrete.eq_of_hom
      (X := ((l.app ⟨op U⟩).toFunctor.obj ((G.map f.op.toLoc).toFunctor.obj x)).down)
      (Y := (((schemeStack B).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
        ((l.app ⟨op V⟩).toFunctor.obj x)).down) (l.naturalityObjIso f.op.toLoc x).hom
  have point (U : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : G.obj U) :
      (b.app U).toFunctor.obj x = (bm.app U).toFunctor.obj x := by
    apply ULift.ext
    apply Discrete.ext
    let t : U.as.unop ⟶ B := ((bm.app U).toFunctor.obj x).down.as
    obtain ⟨O, ho, h⟩ := zariskiSections_of_splitTorusTorsor r v d a
    let c := B.openCoverOfIsOpenCover O ho
    apply Scheme.Cover.hom_ext (c.pullback₁ t)
    intro i
    let f := (c.pullback₁ t).f i
    obtain ⟨s, hs⟩ := h i
    have e : pullback.snd t (c.f i) ≫ s ≫ a.pair.torsorObject.π.left = f ≫ t := by
      rw [hs]
      exact (pullback.condition (f := t) (g := c.f i)).symm
    let y := (G.map f.op.toLoc).toFunctor.obj x
    obtain ⟨w, hw⟩ := (goodPairPrincipalProjection_image a q _ y).mpr
      ⟨pullback.snd t (c.f i) ≫ s, (Category.assoc _ _ _).trans (e.trans (nat bm f x).symm)⟩
    change f ≫ ((b.app U).toFunctor.obj x).down.as = f ≫ ((bm.app U).toFunctor.obj x).down.as
    rw [← nat b f x, ← nat bm f x]
    change ((b.app _).toFunctor.obj y).down.as = ((bm.app _).toFunctor.obj y).down.as
    rw [← hw]
    refine (hb ⟨_, w⟩).trans ?_
    exact Discrete.eq_of_hom (X := Discrete.mk (w.snd.down.as ≫ a.pair.torsorObject.π.left))
      (Y := w.fst.snd.down) w.iso.inv
  have hsub (a : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (x y : (schemeStack B).toSchPseudofunctor.obj a) : Subsingleton (x ⟶ y) :=
    ⟨fun _ _ => Discrete.hom_eq⟩
  have happ (U) : b.app U = bm.app U := by
    apply Cat.Hom.ext
    exact CategoryTheory.Functor.ext (point U) (fun _ _ _ => (hsub U _ _).elim _ _)
  refine ⟨Pseudofunctor.StrongTrans.isoMk (fun U => eqToIso (happ U)) ?_⟩
  intro U V f
  apply Cat.Hom₂.ext
  ext x
  exact (hsub V _ _).elim _ _

end HodgeAtoms
