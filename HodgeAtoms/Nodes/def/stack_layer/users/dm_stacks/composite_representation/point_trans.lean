module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans

/-! # The morphism from the stack of a scheme given by an object of a fibre -/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


/-- The naturality isomorphism of `pointTrans` is the composition isomorphism of `G` at `β`. -/
theorem pointTrans_naturality_hom_app (G : SchPseudofunctor.{u}) (Z : Scheme.{u})
    (β : G.obj ⟨op Z⟩) {b c : LocallyDiscrete Scheme.{u}ᵒᵖ} (v : b ⟶ c)
    (s : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Z)).obj b) :
    ((pointTrans G Z β).naturality v).hom.toNatTrans.app s =
      (G.mapComp (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Z) b.as s).op.toLoc v).hom.toNatTrans.app β := by
  change (G.mapComp' (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Z) b.as s).op.toLoc v _ rfl).hom.toNatTrans.app β = _
  rw [Pseudofunctor.mapComp'_eq_mapComp]

/-- The inverse naturality isomorphism of `pointTrans` is the inverse composition isomorphism of
`G` at `β`. -/
theorem pointTrans_naturality_inv_app (G : SchPseudofunctor.{u}) (Z : Scheme.{u})
    (β : G.obj ⟨op Z⟩) {b c : LocallyDiscrete Scheme.{u}ᵒᵖ} (v : b ⟶ c)
    (s : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Z)).obj b) :
    ((pointTrans G Z β).naturality v).inv.toNatTrans.app s =
      (G.mapComp (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Z) b.as s).op.toLoc v).inv.toNatTrans.app β := by
  change (G.mapComp' (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Z) b.as s).op.toLoc v _ rfl).inv.toNatTrans.app β = _
  rw [Pseudofunctor.mapComp'_eq_mapComp]

end HodgeAtoms.Stack
