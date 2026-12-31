module
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.target_action
public import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_change_group
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms HodgeAtoms.Stack MonoidalCategory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms.Stack

/-- The action of the restricted module on the scheme stack is the
original action precomposed with the change of group on its product. -/
theorem bigJFixed_prefix_scalar {S : Scheme.{0}} (T G : Grp (Over S)) (δ : G ⟶ T)
    (Y : Over S) [ModObj T.X Y] :
    let M : StackOver S := ⟨schemeStack Y.left,schemeStackMap Y.hom⟩
    let a := (schemeTargetAction T Y).choose
    letI : ModObj G.X Y := Mod.scalarRestriction δ.hom.hom Y
    (schemeTargetAction G Y).choose.smul =
      (groupSchemeActionProductChangeGroup δ.hom.hom M).vcomp a.smul := by
  intro M a
  let _ : ModObj G.X Y := Mod.scalarRestriction δ.hom.hom Y
  apply strongTrans_eq_of_pt (P := yoneda.obj Y.left)
  intro V z
  let k := z.snd.down.as ≫ Y.hom
  let g : Over.mk k ⟶ G.X := Over.homMk z.fst.down.as (Discrete.eq_of_hom z.iso.hom)
  let y : Over.mk k ⟶ Y := Over.homMk z.snd.down.as rfl
  let w := ((groupSchemeActionProductChangeGroup δ.hom.hom M).app ⟨op V⟩).toFunctor.obj z
  have hf : w.fst.down.as = (g ≫ δ.hom.hom).left := by
    change ((((groupSchemeActionProductChangeGroup δ.hom.hom M).vcomp
      (actFst (G := T.X) M.toBase)).app ⟨op V⟩).toFunctor.obj z).down.as = _
    rw [groupSchemeActionProductChangeGroup_fst]
    exact schemeStackMap_point_down_as δ.hom.hom.left ⟨op V⟩ z.fst
  have hs : w.snd.down.as = y.left := by
    change ((((groupSchemeActionProductChangeGroup δ.hom.hom M).vcomp
      (groupSchemeActionProjectionPseudofunctor T.X M)).app ⟨op V⟩).toFunctor.obj z).down.as = _
    rw [groupSchemeActionProductChangeGroup_snd]
    rfl
  refine ((schemeTargetAction G Y).choose_spec V z g y rfl rfl).trans
    (Eq.trans ?_ ((schemeTargetAction T Y).choose_spec V w (g ≫ δ.hom.hom) y hf hs).symm)
  have he : g • y = (g ≫ δ.hom.hom) • y := by
    simp only [Hom.smul_def, Mod.scalarRestriction_smul]
    rw [← Category.assoc]
    congr 1
    ext
    simp
  exact congrArg Over.Hom.left he
end HodgeAtoms.Stack
