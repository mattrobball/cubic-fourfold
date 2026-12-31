module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_maps

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false

local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)


local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "pull(" a "," q ")" => twoFibreProductStack a q
local notation "π(" a "," q ")" => pulledCurves a q

theorem nodeCurveArrow {n : ℕ} {B C : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    (m : CurveStackModel n q s) (T : Scheme.{0})
    (x y : C.toSchPseudofunctor.obj ⟨op T⟩)
    (g : fib[q,⟨op T⟩].obj x ⟶ fib[q,⟨op T⟩].obj y)
    (h : (fib[m.c,⟨op T⟩].obj x).val.section_ ≫
      (familyHom ((m.comm.inv.as.app ⟨op T⟩).toNatTrans.app x ≫
        fib[m.b,⟨op T⟩].map g ≫ (m.comm.hom.as.app ⟨op T⟩).toNatTrans.app y)).left =
      (fib[m.c,⟨op T⟩].obj y).val.section_) :
    ∃! f : x ⟶ y, fib[q,⟨op T⟩].map f = g := by
  let t := LocallyDiscrete.mk (op T)
  let e := Cat.Hom.toNatIso (show (q.vcomp m.b).app t ≅ (m.c.vcomp (projection n)).app t from
    { hom := m.comm.hom.as.app t, inv := m.comm.inv.as.app t
      hom_inv_id := congrArg (fun r => r.as.app t) m.comm.hom_inv_id
      inv_hom_id := congrArg (fun r => r.as.app t) m.comm.inv_hom_id })
  let F := fib[m.c,t].prod' fib[q.vcomp s,t]
  let G := fib[m.b,t].prod' fib[s,t]
  have : F.IsEquivalence := m.curve_equiv t
  have : G.IsEquivalence := m.base_equiv t
  let k : fib[m.c,t].obj x ⟶ fib[m.c,t].obj y :=
    ⟨e.inv.app x ≫ fib[m.b,t].map g ≫ e.hom.app y, by
      apply SplitEpi.ext
      exact h⟩
  obtain ⟨f,hf⟩ := F.map_surjective (X := x) (Y := y) (k, fib[s,t].map g)
  have eq (l : x ⟶ y) : (fib[m.c,t].map l).hom =
      e.inv.app x ≫ fib[m.b,t].map (fib[q,t].map l) ≫ e.hom.app y := by
    have hn := e.hom.naturality l
    change fib[m.b,t].map (fib[q,t].map l) ≫ e.hom.app y =
      e.hom.app x ≫ (fib[m.c,t].map l).hom at hn
    rw [hn, Iso.inv_hom_id_app_assoc]
  have hf₁ : fib[m.c,t].map f = k := congrArg Prod.fst hf
  have hf₂ : fib[s,t].map (fib[q,t].map f) = fib[s,t].map g := congrArg Prod.snd hf
  refine ⟨f, ?_, fun l hl => ?_⟩
  · apply G.map_injective
    refine Prod.ext ?_ hf₂
    change fib[m.b,t].map (fib[q,t].map f) = fib[m.b,t].map g
    apply (cancel_epi (e.inv.app x)).1
    apply (cancel_mono (e.hom.app y)).1
    rw [Category.assoc, Category.assoc, ← eq f, hf₁]
  · apply F.map_injective
    rw [hf]
    refine Prod.ext ?_ ?_
    · change fib[m.c,t].map l = k
      apply CategoryTheory.Functor.Elements.hom_ext
      rw [eq l, hl]
    · exact congrArg fib[s,t].map hl

end HodgeAtoms.Stack
