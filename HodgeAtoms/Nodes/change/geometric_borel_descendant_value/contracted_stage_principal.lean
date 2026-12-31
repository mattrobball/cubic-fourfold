module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_cover
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver
public import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.mk

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S0" => Spec (CommRingCat.of ℂ)
local notation "G" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0, 0} (Fin 1))

/-- An object of the base-changed torsor cover of a good pair at a test scheme `S0`. -/
def principalCoverPointObj
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) 1 v d)
    {Q : StackOver S0}
    (q : StackOver.Hom Q (quotientStackOver (G).X (Over.mk (𝟙 S0))))
    (mz : (a.mixed q).X.toSchPseudofunctor.obj ⟨op S0⟩)
    (u : Over.mk (𝟙 S0) ⟶ a.pair.torsorObject.E)
    (hbase : schemeStackObj
        (((StackOver.twoFibreProductSnd q a.classifying).left.app ⟨op S0⟩).toFunctor.obj mz) =
      u.left ≫ a.pair.torsorObject.π.left) :
    (a.principalCover q).X.toSchPseudofunctor.obj ⟨op S0⟩ := by
  let torsorProjection := a.pair.torsorObject.π
  let b : StackOver.Hom (schemeOverStack a.pair.torsorObject.E)
      (schemeOverStack a.pair.quotient) :=
    StackOver.Hom.mk' (overStackMap torsorProjection) (fun T x => by
      change (pt (yoneda.obj a.pair.torsorObject.E.left) x ≫ torsorProjection.left) ≫
          a.pair.quotient.hom =
        pt (yoneda.obj a.pair.torsorObject.E.left) x ≫ a.pair.torsorObject.E.hom
      rw [Category.assoc, torsorProjection.w])
  let fst := mz
  let fimage :=
    ((StackOver.twoFibreProductSnd q a.classifying).left.app ⟨op S0⟩).toFunctor.obj mz
  let eobj : (StackOver.ofAlgSpace
      (Over.mk (Spaces.AlgSpace.ofScheme.map a.pair.torsorObject.E.hom))).X.toSchPseudofunctor.obj
      ⟨op S0⟩ := ⟨⟨u.left⟩⟩
  have hb : schemeStackObj ((b.left.app ⟨op S0⟩).toFunctor.obj eobj) =
      u.left ≫ a.pair.torsorObject.π.left := by
    rfl
  let iso : fimage ≅ (b.left.app ⟨op S0⟩).toFunctor.obj eobj :=
    schemeStack_iso_mk (hbase.trans hb.symm)
  exact ⟨fst, eobj, iso⟩

end HodgeAtoms
