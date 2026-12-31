module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.overStackMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

variable {k : Type u} [Field k] {r : ℕ} {v d : ℤ}

/-- The base change of the pair's own torsor along the projection of the
mixed stage to its base. -/
@[blueprint "good_pair_principal_cover"]
def EdidinGrahamStablePair.principalCover {Q : StackOver (Spec (CommRingCat.of k))}
    (a : EdidinGrahamStablePair (K := k) r v d)
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))))
      (Over.mk (𝟙 (Spec (CommRingCat.of k)))))) : StackOver (Spec (CommRingCat.of k)) := by
  let torsorProjection := a.pair.torsorObject.π
  let b : StackOver.Hom (schemeOverStack a.pair.torsorObject.E) (schemeOverStack a.pair.quotient) :=
    StackOver.Hom.mk' (overStackMap torsorProjection) (fun T x => by
      change (pt (yoneda.obj a.pair.torsorObject.E.left) x ≫ torsorProjection.left) ≫ a.pair.quotient.hom =
        pt (yoneda.obj a.pair.torsorObject.E.left) x ≫ a.pair.torsorObject.E.hom
      rw [Category.assoc, torsorProjection.w])
  exact StackOver.twoFibreProduct (StackOver.twoFibreProductSnd q a.classifying) b

end HodgeAtoms.Stack
