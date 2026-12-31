module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_cover_descent
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_principal
import HodgeAtoms.Nodes.def.stack_layer.presheaf_pseudofunctor_public.homOfEq

public section

open CategoryTheory Limits Opposite AlgebraicGeometry HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms


set_option backward.isDefEq.respectTransparency false
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
/-- A mixed quotient morphism over the pair quotient is fully faithful
if it lifts fibre isomorphisms uniquely at fixed principal coordinate. -/
theorem mixedHomBijectiveOfFixed {k : Type} [Field k] {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    {Q : StackOver (Spec (CommRingCat.of k))}
    (q : StackOver.Hom Q (quotientStackOver
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))).X
      (Over.mk (𝟙 (Spec (CommRingCat.of k)))))) :
    let D := (a.mixed q).X.toSchPseudofunctor
    let C := (a.principalCover q).X.toSchPseudofunctor
    let b := (StackOver.twoFibreProductSnd q a.classifying).left
    ∀ {F : SchPseudofunctor.{0}} [F.IsPrestack Scheme.fppfTopology]
      (_ : ∀ V, IsGroupoid (F.obj ⟨op V⟩))
      (p : F ⟶ (schemeStack a.pair.quotient.left).toSchPseudofunctor)
      (Φ : D ⟶ F), Nonempty (Φ ≫ p ≅ b) →
      let g : C ⟶ F := (a.principalProjection q).left ≫ Φ
      (∀ (V : Scheme.{0}) (x y : C.obj ⟨op V⟩), x.snd.down.as = y.snd.down.as →
        ∀ r : (g.app ⟨op V⟩).toFunctor.obj x ≅ (g.app ⟨op V⟩).toFunctor.obj y,
          ∃! m : x ⟶ y, (g.app ⟨op V⟩).toFunctor.map m = r.hom) →
      ∀ (V : Scheme.{0}) (x y : D.obj ⟨op V⟩),
        Function.Bijective (fun m : x ⟶ y => (Φ.app ⟨op V⟩).toFunctor.map m) := by
  intro D C b F inst hF p Φ he g hg
  obtain ⟨e⟩ := he
  have := a.pair.torsorObject.isTorsor.isFlat
  have := a.pair.torsorObject.isTorsor.isSurjective
  have := a.pair.torsorObject.isTorsor.locallyOfFinitePresentation
  have hd : D.IsStack Scheme.fppfTopology := (a.mixed q).X.isStack
  refine bijective_of_principalCover a.pair.torsorObject.π.left Φ b p e ?_
  intro V x y u hx hy
  let X : C.obj ⟨op V⟩ := ⟨x,⟨⟨u⟩⟩,schemeStack_iso_mk hx⟩
  let Y : C.obj ⟨op V⟩ := ⟨y,⟨⟨u⟩⟩,schemeStack_iso_mk hy⟩
  haveI := hF V
  apply (Function.bijective_iff_existsUnique _).mpr
  intro r
  obtain ⟨m,hm,hu⟩ := hg V X Y rfl (asIso r)
  refine ⟨m.fst,hm,?_⟩
  intro n hn
  let n' : X ⟶ Y :=
    { fst := n
      snd := 𝟙 X.snd
      w := Subsingleton.elim (α := Discrete.mk _ ⟶ Discrete.mk _) _ _ }
  exact congrArg (fun l : X ⟶ Y => l.fst) (hu n' hn)

end HodgeAtoms
