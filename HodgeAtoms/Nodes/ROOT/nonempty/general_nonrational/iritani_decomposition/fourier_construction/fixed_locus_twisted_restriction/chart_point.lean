module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_test
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_value
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.source.squares
public noncomputable section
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
local notation "h[" T "]" => schemeStack T
local notation "π(" a "," q ")" => pulledCurves a q
variable {n : ℕ} {B C D : StackInGroupoids.{0}} {q : StackInGroupoids.Hom C B}
    {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    (m : CurveStackModel n q s) (a : StackInGroupoids.Hom D B)
    {T : Scheme.{0}} (d : StackInGroupoids.Hom (schemeStack T) D)

theorem bigJFixed_chart_point {X : Scheme.{0}} (p : X ⟶ T)
    (v : StackInGroupoids.Hom (schemeStack X) C)
    (c : Cell(schemeStack X,B; v.vcomp q,
      (schemeStackMap p).vcomp (((schemeStackMap (𝟙 T)).vcomp d).vcomp a)))
    {f : yoneda.obj X ⟶ (m.family (fib[a,⟨op T⟩].obj (fib[d,⟨op T⟩].obj ⟨⟨𝟙 T⟩⟩))).space.left.obj}
    (V : NodeChartRepresentation m a d (𝟙 T) p f) :
    let b := (schemeStackMap (𝟙 T)).vcomp d
    let e := Pseudofunctor.StrongTrans.associator (schemeStackMap p) b a ≪≫ c.symm
    let l := TauCeti.Stack.twoFiberProduct.lift.{1,0} a q ((schemeStackMap p).vcomp b) v e
    let o := TauCeti.Stack.twoFiberProduct.liftCompFst.{1,0} a q ((schemeStackMap p).vcomp b) v e
    V.v = l → HEq V.cell o →
    ∀ {S : Scheme.{0}} (x : (schemeStack X).toSchPseudofunctor.obj ⟨op S⟩)
      {y : (schemeStack T).toSchPseudofunctor.obj ⟨op S⟩}
      {w : (twoFibreProductStack a q).toSchPseudofunctor.obj ⟨op S⟩}
      (α : fib[v,⟨op S⟩].obj x ⟶ w.snd)
      (β : fib[schemeStackMap p,⟨op S⟩].obj x ⟶ y)
      (δ : w.fst ⟶ fib[b,⟨op S⟩].obj y),
      fib[q,⟨op S⟩].map α ≫ w.iso.inv ≫ fib[a,⟨op S⟩].map δ =
        cellAt c.hom ⟨op S⟩ x ≫ fib[a,⟨op S⟩].map (fib[b,⟨op S⟩].map β) →
    yoneda.map x.down.as ≫ f =
      (m.point a S w).hom ≫ (m.familyMap (fib[a,⟨op S⟩].map δ)).hom ≫
        HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map (a.vcomp m.b)).map
          ((CoGrothendieck.map d).map (nodeChartArrow (y.down.as ≫ 𝟙 T)))) := by
  intro b e l o hv ho S x y w α β δ h
  have hl : (fib[l,⟨op S⟩].obj x).iso.inv = cellAt c.hom ⟨op S⟩ x := by
    change cellAt (c ≪≫ (Pseudofunctor.StrongTrans.associator (schemeStackMap p) b a).symm).hom _ _ = _
    rw [DmSquare.cellAt_trans_hom, Iso.symm_hom, DmSquare.cellAt_associator_inv]
    exact Category.comp_id _
  let u := fib[b,⟨op S⟩].map β ≫ inv δ
  have hu : u ≫ δ = fib[b,⟨op S⟩].map β := by
    unfold u
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  let t : fib[l,⟨op S⟩].obj x ⟶ w := by
    refine ⟨u,α,?_⟩
    apply (cancel_epi (fib[l,⟨op S⟩].obj x).iso.inv).mp
    rw [← Category.assoc, Iso.inv_hom_id_assoc, hl]
    have eq : fib[q,⟨op S⟩].map α ≫ w.iso.inv = cellAt c.hom ⟨op S⟩ x ≫ fib[a,⟨op S⟩].map u := by
      apply (cancel_mono (fib[a,⟨op S⟩].map δ)).mp
      rw [Category.assoc, Category.assoc, ← Functor.map_comp, hu]
      exact h
    erw [← eq, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  cases V with
  | mk v' o' hc hf =>
    dsimp only at hv ho
    subst v'
    cases eq_of_heq ho
    exact nodeChartValue m a d (𝟙 T) ⟨l,o,hc,hf⟩ x t β δ (hu.trans (Category.id_comp _).symm)
end HodgeAtoms.Stack
