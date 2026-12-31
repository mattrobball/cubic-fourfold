module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_change_group
import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.action_product_cell
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.vcomp_assoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

/-!
# Two changes of groups of an action product
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] Pseudofunctor.StrongTrans.homCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- The changes of groups along `ρ` and along `σ` compose to the one along `ρ ≫ σ`, up to a
2-isomorphism. -/
theorem nonempty_changeGroup_compCell {S : Scheme.{u}} {G H K : Over S} (ρ : G ⟶ H) (σ : H ⟶ K)
    (X : StackOver S) :
    Nonempty (Cell((groupSchemeActionProduct G X).X, (groupSchemeActionProduct K X).X;
      (groupSchemeActionProductChangeGroup ρ X).vcomp (groupSchemeActionProductChangeGroup σ X),
      groupSchemeActionProductChangeGroup (ρ ≫ σ) X)) := by
  let r := groupSchemeActionProductChangeGroup ρ X
  let s := groupSchemeActionProductChangeGroup σ X
  let g := actFst (G := G) X.toBase
  let h := actFst (G := H) X.toBase
  let l := actFst (G := K) X.toBase
  have e : (r.vcomp s).vcomp l = (groupSchemeActionProductChangeGroup (ρ ≫ σ) X).vcomp l := by
    calc (r.vcomp s).vcomp l = r.vcomp (s.vcomp l) := (vcomp_assoc_schemeStack r s l).symm
      _ = r.vcomp (h.vcomp (schemeStackMap σ.left)) :=
        congrArg (fun z : StackInGroupoids.Hom (groupSchemeActionProduct H X).X
          (schemeStack K.left) => r.vcomp z) (groupSchemeActionProductChangeGroup_fst σ X)
      _ = (r.vcomp h).vcomp (schemeStackMap σ.left) := vcomp_assoc_schemeStack r h _
      _ = (g.vcomp (schemeStackMap ρ.left)).vcomp (schemeStackMap σ.left) :=
        congrArg (fun z : StackInGroupoids.Hom (groupSchemeActionProduct G X).X
          (schemeStack H.left) => z.vcomp (schemeStackMap σ.left))
          (groupSchemeActionProductChangeGroup_fst ρ X)
      _ = g.vcomp ((schemeStackMap ρ.left).vcomp (schemeStackMap σ.left)) :=
        (vcomp_assoc_schemeStack g _ _).symm
      _ = g.vcomp (schemeStackMap (ρ.left ≫ σ.left)) :=
        congrArg (fun z : StackInGroupoids.Hom (schemeStack G.left) (schemeStack K.left) =>
          g.vcomp z) (schemeStackMap_comp_eq ρ.left σ.left).symm
      _ = _ := (groupSchemeActionProductChangeGroup_fst (ρ ≫ σ) X).symm
  obtain ⟨c, _⟩ := exists_actionProductCell K X (r.vcomp s)
    (groupSchemeActionProductChangeGroup (ρ ≫ σ) X) e
    (Bicategory.associator (B := SchPseudofunctor.{u}) r s
        (groupSchemeActionProjectionPseudofunctor K X) ≪≫
      eqToIso ((congrArg (fun z : StackInGroupoids.Hom (groupSchemeActionProduct H X).X X.X =>
          r.vcomp z) (groupSchemeActionProductChangeGroup_snd σ X)).trans
        ((groupSchemeActionProductChangeGroup_snd ρ X).trans
          (groupSchemeActionProductChangeGroup_snd (ρ ≫ σ) X).symm)))
  exact ⟨c⟩

end HodgeAtoms
