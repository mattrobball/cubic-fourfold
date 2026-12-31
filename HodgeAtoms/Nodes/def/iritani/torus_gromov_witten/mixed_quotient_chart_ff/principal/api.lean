module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.mixed_quotient_chart_ff
import all HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.mixed_quotient_chart_ff

public section

open CategoryTheory Limits Opposite AlgebraicGeometry HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms


set_option backward.isDefEq.respectTransparency false
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms

/-- At a fixed principal coordinate projection induces a bijection on
arrows, also after inclusion in the total categories. -/
theorem principalCoverHomEquiv {k : Type} [Field k] {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    {Q : StackOver (Spec (CommRingCat.of k))}
    (q : StackOver.Hom Q (quotientStackOver
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))).X
      (Over.mk (𝟙 (Spec (CommRingCat.of k)))))) (V : Scheme.{0}) :
    let C := (a.principalCover q).X.toSchPseudofunctor
    let D := (a.mixed q).X.toSchPseudofunctor
    ∀ (x y : C.obj ⟨op V⟩), x.snd.down.as = y.snd.down.as →
      ∃ (_ : x.fst.snd ⟶ y.fst.snd) (e : (x ⟶ y) ≃ (x.fst ⟶ y.fst)),
        ∀ f, (map (a.principalProjection q).left).map
          ((Pseudofunctor.CoGrothendieck.ι C V).map f) =
          (Pseudofunctor.CoGrothendieck.ι D V).map (e f) := by
  intro C D x y hu
  let g : x.snd ⟶ y.snd := homOfEq (yoneda.obj a.pair.torsorObject.E.left) hu
  let h : x.fst.snd ⟶ y.fst.snd := x.iso.hom ≫
    ((overStackMap a.pair.torsorObject.π).app ⟨op V⟩).toFunctor.map g ≫ y.iso.inv
  let e : (x ⟶ y) ≃ (x.fst ⟶ y.fst) :=
    { toFun := fun f => f.fst
      invFun := fun f => { fst := f, snd := g, w := Subsingleton.elim (α := Discrete.mk _ ⟶ Discrete.mk _) _ _ }
      left_inv := fun f => by
        apply CategoricalPullback.Hom.ext
        · rfl
        · exact Subsingleton.elim (α := Discrete.mk _ ⟶ Discrete.mk _) _ _
      right_inv := fun _ => rfl }
  exact ⟨h,e,fun f => coGroth_map_ι (a.principalProjection q).left V f⟩

end HodgeAtoms
