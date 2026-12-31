module

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.target_action
public import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_change_group
public import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt

public section

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits Opposite TauCeti.AlgebraicGeometry
open CartesianMonoidalCategory MonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The action of a group scheme on the stack of a scheme, restricted along a homomorphism
of group schemes, is the change of group followed by the original action. -/
theorem bigJFixed_scheme_target_change {S : Scheme.{u}} {G T : Grp (Over S)} (δ : G ⟶ T)
    (Y : Over S) [ModObj T.X Y] :
    let a := (schemeTargetAction T Y).choose
    letI := CategoryTheory.Mod.scalarRestriction δ.hom.hom Y
    (schemeTargetAction G Y).choose.smul =
      (groupSchemeActionProductChangeGroup δ.hom.hom
        (⟨schemeStack Y.left, schemeStackMap Y.hom⟩ : StackOver S)).vcomp a.smul := by
  intro a
  let inst : ModObj G.X Y := CategoryTheory.Mod.scalarRestriction δ.hom.hom Y
  apply strongTrans_eq_of_pt (P := yoneda.obj Y.left)
  intro V z
  have aux : ∀ {X Z : Scheme.{u}} (f : X ⟶ Z)
      (c : (schemeStack X).toSchPseudofunctor.obj ⟨op V⟩),
      (((Pseudofunctor.StrongTrans.app (schemeStackMap f) ⟨op V⟩).toFunctor).obj c).down.as = c.down.as ≫ f := by
    intro X Z f c
    rw [schemeStackMap_def]
    rfl
  let M : StackOver S := ⟨schemeStack Y.left, schemeStackMap Y.hom⟩
  let k := z.snd.down.as ≫ Y.hom
  let g : Over.mk k ⟶ G.X := Over.homMk z.fst.down.as (Discrete.eq_of_hom z.iso.hom)
  let y : Over.mk k ⟶ Y := Over.homMk z.snd.down.as rfl
  have e1 := (schemeTargetAction G Y).choose_spec V z g y rfl rfl
  have hf : (((Pseudofunctor.StrongTrans.app (groupSchemeActionProductChangeGroup δ.hom.hom M) ⟨op V⟩).toFunctor).obj z).fst.down.as =
      (g ≫ δ.hom.hom).left :=
    (congrArg (fun j : StackInGroupoids.Hom (groupSchemeActionProduct G.X M).X
        (schemeStack T.X.left) => (((Pseudofunctor.StrongTrans.app (j) ⟨op V⟩).toFunctor).obj z).down.as)
      (groupSchemeActionProductChangeGroup_fst δ.hom.hom M)).trans (aux δ.hom.hom.left _)
  have hs : (((Pseudofunctor.StrongTrans.app (groupSchemeActionProductChangeGroup δ.hom.hom M) ⟨op V⟩).toFunctor).obj z).snd.down.as =
      y.left :=
    congrArg (fun j : StackInGroupoids.Hom (groupSchemeActionProduct G.X M).X M.X =>
      (((Pseudofunctor.StrongTrans.app (j) ⟨op V⟩).toFunctor).obj z).down.as) (groupSchemeActionProductChangeGroup_snd δ.hom.hom M)
  have e2 := (schemeTargetAction T Y).choose_spec V
    (((Pseudofunctor.StrongTrans.app (groupSchemeActionProductChangeGroup δ.hom.hom M) ⟨op V⟩).toFunctor).obj z) (g ≫ δ.hom.hom) y hf hs
  have hsm : (ModObj.smul (M := G.X) (X := Y)) =
      δ.hom.hom ▷ Y ≫ ModObj.smul (M := T.X) (X := Y) := rfl
  have e3 : g • y = (g ≫ δ.hom.hom) • y := by
    rw [Hom.smul_def, Hom.smul_def, hsm, ← Category.assoc, lift_whiskerRight]
  have fin : ((a.smul.app ⟨op V⟩).toFunctor.obj
      (((Pseudofunctor.StrongTrans.app (groupSchemeActionProductChangeGroup δ.hom.hom M) ⟨op V⟩).toFunctor).obj z)).down.as =
      (((schemeTargetAction G Y).choose.smul.app ⟨op V⟩).toFunctor.obj z).down.as :=
    e2.trans ((congrArg Over.Hom.left e3).symm.trans e1.symm)
  exact fin.symm

end HodgeAtoms.Stack
