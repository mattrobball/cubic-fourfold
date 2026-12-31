module

public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.labelled_cancel

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

/-- Extend a comparison on one chart to the second by the terminal
arrow. Restriction to a given point recovers its specified second lift. -/
theorem regularSpecialization_firstLift {D Y : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom D Y)
    {a b x : D.toSchPseudofunctor.CoGrothendieck}
    {u v h : Y.toSchPseudofunctor.CoGrothendieck}
    (ta : (map p).obj a ⟶ u) (tb : (map p).obj b ⟶ v)
    (ht : Nonempty (IsTerminal (CostructuredArrow.mk tb)))
    (F : h ⟶ u) (G : h ⟶ v) (r : (map p).obj x ⟶ h)
    (d : x ⟶ a) (e : x ⟶ b)
    (hd : (map p).map d ≫ ta = r ≫ F) (he : (map p).map e ≫ tb = r ≫ G)
    {S : Scheme.{0}} (q : S ⟶ h.base) (l : S ⟶ a.base)
    (hl : l ≫ ta.base = q ≫ F.base)
    (w : x.base ⟶ S) (hw : w ≫ q = r.base) (hw' : w ≫ l = d.base)
    {B : Scheme.{0}} (par : ∀ y : D.toSchPseudofunctor.CoGrothendieck, y.base ⟶ B)
    (hp : ∀ {y y' : D.toSchPseudofunctor.CoGrothendieck} (i : y ⟶ y'), i.base ≫ par y' = par y) :
    ∃ m : S ⟶ b.base, m ≫ tb.base = q ≫ G.base ∧
      m ≫ par b = l ≫ par a ∧ w ≫ m = e.base := by
  let y : D.toSchPseudofunctor.CoGrothendieck :=
    ⟨S, (D.toSchPseudofunctor.map l.op.toLoc).toFunctor.obj a.fiber⟩
  let i : y ⟶ a := ⟨l, 𝟙 _⟩
  obtain ⟨j,hj,ej⟩ := StackBigFlatSite.factor_over _ Y.isGroupoid
    ((map p).map i ≫ ta) F q hl.symm
  obtain ⟨m,hm,-⟩ := (terminal_arrow_iff tb).mp ht y (j ≫ G)
  obtain ⟨z,hz,ez⟩ := StackBigFlatSite.factor_over _ D.isGroupoid d i w hw'
  have hzr : (map p).map z ≫ j = r := by
    apply HodgeAtoms.coGrothendieck_cancel (fun U => Y.isGroupoid U.unop) _ _ F
    · change z.base ≫ j.base = r.base
      rw [hz, hj, hw]
    · rw [Category.assoc, ej, ← Category.assoc, ← Functor.map_comp, ez, hd]
  have hze : z ≫ m = e := by
    apply ((terminal_arrow_iff tb).mp ht x (r ≫ G)).unique _ he
    rw [Functor.map_comp, Category.assoc, hm, ← Category.assoc, hzr]
  refine ⟨m.base, ?_, (hp m).trans (hp i).symm, ?_⟩
  · have eq : m.base ≫ tb.base = j.base ≫ G.base := congrArg (fun f => f.base) hm
    exact eq.trans (congrArg (· ≫ G.base) hj)
  · rw [← hz]
    exact congrArg (fun f => f.base) hze
end HodgeAtoms.Stack
