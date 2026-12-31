module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.actFst
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProduct
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProjectionPseudofunctor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.groupToBase
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_fst
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_snd
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The morphism `ρ ×_S id_Y : G ×_S Y ⟶ H ×_S Y` of action products induced by a morphism
`ρ : G ⟶ H` of schemes over `S`, constructed as the strict pairing into the 2-fibre product. -/
@[blueprint "group_scheme_action_product_change_group"]
def groupSchemeActionProductChangeGroup {S : Scheme.{u}} {G H : Over S}
    (ρ : G ⟶ H) (Y : StackOver S) :
    StackInGroupoids.Hom
      (groupSchemeActionProduct G Y).X
      (groupSchemeActionProduct H Y).X :=
  schemeStackPullbackPair
    (f := (schemeOverStack H).toBase) (g := Y.toBase)
    ((actFst (G := G) Y.toBase).vcomp (schemeStackMap ρ.left))
    (groupSchemeActionProjectionPseudofunctor G Y)
    (by
      apply strongTrans_eq_of_pt (P := yoneda.obj S)
      intro V x
      let a : V ⟶ G.left := x.fst.down.as
      have hρ : (a ≫ ρ.left) ≫ H.hom = a ≫ G.hom :=
        (Category.assoc a ρ.left H.hom).trans (congrArg (a ≫ ·) (Over.w ρ))
      exact hρ.trans (Discrete.eq_of_hom x.iso.hom))

/-- The change-of-group map `ρ ×_S id_Y` intertwines the first projections via `schemeStackMap ρ.left`. -/
theorem groupSchemeActionProductChangeGroup_fst {S : Scheme.{u}} {G H : Over S}
    (ρ : G ⟶ H) (Y : StackOver S) :
    (groupSchemeActionProductChangeGroup ρ Y).vcomp (actFst (G := H) Y.toBase) =
      (actFst (G := G) Y.toBase).vcomp (schemeStackMap ρ.left) :=
  schemeStackPullbackPair_fst _ _ _

/-- The change-of-group map `ρ ×_S id_Y` commutes strictly with the second projections onto `Y`. -/
theorem groupSchemeActionProductChangeGroup_snd {S : Scheme.{u}} {G H : Over S}
    (ρ : G ⟶ H) (Y : StackOver S) :
    (groupSchemeActionProductChangeGroup ρ Y).vcomp
        (groupSchemeActionProjectionPseudofunctor H Y) =
      groupSchemeActionProjectionPseudofunctor G Y :=
  schemeStackPullbackPair_snd _ _ _

end HodgeAtoms.Stack
