module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.actFst
public import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_change_group
import HodgeAtoms.Nodes.Concepts.classical_fixed_cotangent_obstruction_map.product_base_cell
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.groupToBase
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_fst
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.vcomp_assoc
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt

/-!
# The base square of a change of groups

The map of action products `ρ × 1 : G × X ⟶ T × X` lies over a map from `G` to the action product of
`T` with the base.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- Let `m` be the map from `T × X` to `T × S` which is the identity on `T`. There are a map `b` from
`G` to `T × S` and a two-cell from `(ρ × 1) ≫ m` to the projection to `G` followed by `b`. -/
theorem exists_changeGroup_baseCell {S : Scheme.{u}} {G T : Over S} (ρ : G ⟶ T) (X : StackOver S)
    (m : StackInGroupoids.Hom (groupSchemeActionProduct T X).X
      (groupSchemeActionProduct T
        ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩).X)
    (hm : m.vcomp (actFst (G := T) (𝟙 (schemeStack S).toSchPseudofunctor)) =
      actFst (G := T) X.toBase) :
    ∃ b : StackInGroupoids.Hom (schemeStack G.left)
        (groupSchemeActionProduct T
          ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩).X,
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (groupSchemeActionProduct G X).X.toSchPseudofunctor)
        (G := (groupSchemeActionProduct T
          ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩).X.toSchPseudofunctor))
        ((groupSchemeActionProductChangeGroup ρ X).vcomp m) ((actFst (G := G) X.toBase).vcomp b)) := by
  let t := actFst (G := T) (𝟙 (schemeStack S).toSchPseudofunctor)
  let b : StackInGroupoids.Hom (schemeStack G.left) (groupSchemeActionProduct T
      ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩).X :=
    schemeStackPullbackPair (f := (schemeOverStack T).toBase)
      (g := 𝟙 (schemeStack S).toSchPseudofunctor) (schemeStackMap ρ.left) (groupToBase (G := G)) (by
        apply strongTrans_eq_of_pt (P := yoneda.obj S)
        intro V x
        let a : V ⟶ G.left := x.down.as
        exact (Category.assoc a ρ.left T.hom).trans (congrArg (a ≫ ·) (Over.w ρ)))
  have hb : b.vcomp t = schemeStackMap ρ.left := schemeStackPullbackPair_fst _ _ _
  refine ⟨b, actionProductBase_iso_of_fst (G := T)
    ((groupSchemeActionProductChangeGroup ρ X).vcomp m) ((actFst (G := G) X.toBase).vcomp b)
    (eqToIso ?_)⟩
  change ((groupSchemeActionProductChangeGroup ρ X).vcomp m).vcomp t =
    ((actFst (G := G) X.toBase).vcomp b).vcomp t
  calc
    _ = (groupSchemeActionProductChangeGroup ρ X).vcomp (m.vcomp t) :=
      (vcomp_assoc_schemeStack _ m t).symm
    _ = (groupSchemeActionProductChangeGroup ρ X).vcomp (actFst (G := T) X.toBase) :=
      congrArg (fun z : StackInGroupoids.Hom (groupSchemeActionProduct T X).X (schemeStack T.left) =>
        (groupSchemeActionProductChangeGroup ρ X).vcomp z) hm
    _ = (actFst (G := G) X.toBase).vcomp (schemeStackMap ρ.left) :=
      groupSchemeActionProductChangeGroup_fst ρ X
    _ = (actFst (G := G) X.toBase).vcomp (b.vcomp t) :=
      congrArg (fun z : StackInGroupoids.Hom (schemeStack G.left) (schemeStack T.left) =>
        (actFst (G := G) X.toBase).vcomp z) hb.symm
    _ = _ := vcomp_assoc_schemeStack _ b t

end HodgeAtoms
