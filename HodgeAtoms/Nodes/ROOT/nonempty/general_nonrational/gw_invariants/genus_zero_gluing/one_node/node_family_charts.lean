module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_represent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_leg
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_mark
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_union
import HodgeAtoms.Nodes.def.chow.bivariant_cap.cells
import HodgeAtoms.Nodes.def.chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.def.chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.matching_open
import HodgeAtoms.Nodes.def.stack_layer.marked_curve_stack.total_map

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

theorem nodeFamilyCharts {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
    {e : OneNodeMarks i₁ i₂ ≃ Fin k} {B C B₁ C₁ B₂ C₂ D : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {q₁ : StackInGroupoids.Hom C₁ B₁} {q₂ : StackInGroupoids.Hom C₂ B₂}
    {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    {s₁ : StackInGroupoids.Hom B₁ (schemeStack (Spec (.of ℂ)))}
    {s₂ : StackInGroupoids.Hom B₂ (schemeStack (Spec (.of ℂ)))}
    {m : CurveStackModel k q s} {m₁ : CurveStackModel n₁ q₁ s₁} {m₂ : CurveStackModel n₂ q₂ s₂}
    {γ : StackInGroupoids.Hom D B} {a₁ : StackInGroupoids.Hom D B₁} {a₂ : StackInGroupoids.Hom D B₂}
    (H : OneNodeCurveCutGluing (F := D.toSchPseudofunctor) i₁ i₂ e
      (Pseudofunctor.StrongTrans.vcomp a₁ m₁.b) (Pseudofunctor.StrongTrans.vcomp a₂ m₂.b)
      (Pseudofunctor.StrongTrans.vcomp γ m.b))
    (l : StackInGroupoids.Hom pull(a₁,q₁) pull(γ,q))
    (r : StackInGroupoids.Hom pull(a₂,q₂) pull(γ,q))
    (σ : StackInGroupoids.Hom D pull(a₁,q₁))
    (t : StackInGroupoids.Hom D pull(a₂,q₂))
    (overL : Cell(pull(a₁,q₁), D; π(a₁,q₁), l.vcomp π(γ,q)))
    (overR : Cell(pull(a₂,q₂), D; π(a₂,q₂), r.vcomp π(γ,q)))
    (sectionL : Cell(D, D; Pseudofunctor.StrongTrans.id D.toSchPseudofunctor, σ.vcomp π(a₁,q₁)))
    (sectionR : Cell(D, D; Pseudofunctor.StrongTrans.id D.toSchPseudofunctor, t.vcomp π(a₂,q₂)))
    (left_point : ∀ (T : Scheme.{0}) (w : (twoFibreProductStack a₁ q₁).toSchPseudofunctor.obj ⟨op T⟩),
    m.point γ T (fib[l,⟨op T⟩].obj w) ≫
        m.familyMap (fib[γ,⟨op T⟩].map ((overL.inv.as.app ⟨op T⟩).toNatTrans.app w)) =
      m₁.point a₁ T w ≫ (H.glue (CoGrothendieck.mk T (fib[(pulledCurves a₁ q₁),⟨op T⟩].obj w))).left.left)
    (right_point : ∀ (T : Scheme.{0}) (w : (twoFibreProductStack a₂ q₂).toSchPseudofunctor.obj ⟨op T⟩),
    m.point γ T (fib[r,⟨op T⟩].obj w) ≫
        m.familyMap (fib[γ,⟨op T⟩].map ((overR.inv.as.app ⟨op T⟩).toNatTrans.app w)) =
      m₂.point a₂ T w ≫ (H.glue (CoGrothendieck.mk T (fib[(pulledCurves a₂ q₂),⟨op T⟩].obj w))).right.left)
    (left_mark : ∀ (T : Scheme.{0}) (d : D.toSchPseudofunctor.obj ⟨op T⟩),
    m₁.point a₁ T (fib[σ,⟨op T⟩].obj d) ≫
        m₁.familyMap (fib[a₁,⟨op T⟩].map ((sectionL.inv.as.app ⟨op T⟩).toNatTrans.app d)) =
      (m₁.family (fib[a₁,⟨op T⟩].obj d)).marking i₁)
    (right_mark : ∀ (T : Scheme.{0}) (d : D.toSchPseudofunctor.obj ⟨op T⟩),
    m₂.point a₂ T (fib[t,⟨op T⟩].obj d) ≫
        m₂.familyMap (fib[a₂,⟨op T⟩].map ((sectionR.inv.as.app ⟨op T⟩).toNatTrans.app d)) =
      (m₂.family (fib[a₂,⟨op T⟩].obj d)).marking i₂)
    : ∀ (T : Scheme.{0}) (d : StackInGroupoids.Hom (schemeStack T) D),
    ∃ (V VL VR VZ : Scheme.{0}) (v : StackInGroupoids.Hom (schemeStack V) (twoFibreProductStack π(γ,q) d))
      (jL : VZ ⟶ VL) (jR : VZ ⟶ VR) (iL : VL ⟶ V) (iR : VR ⟶ V)
      (vL : StackInGroupoids.Hom (schemeStack VL) pull(a₁,q₁)) (vR : StackInGroupoids.Hom (schemeStack VR) pull(a₂,q₂))
      (vZ : StackInGroupoids.Hom (schemeStack VZ) D),
      let vC : StackInGroupoids.Hom (schemeStack V) pull(γ,q) :=
        v.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π(γ,q) d)
      IsRepresentableWith (HoldsViaSome @Etale) v ∧ IsRepresentableWith (HoldsViaSome @Surjective) v ∧
      AlgebraicGeometry.IsClosedImmersion jL ∧ AlgebraicGeometry.IsClosedImmersion jR ∧ AlgebraicGeometry.IsClosedImmersion iL ∧ AlgebraicGeometry.IsClosedImmersion iR ∧
      IsPushout jL jR iL iR ∧ IsTwoCartesian vL (schemeStackMap iL) l vC ∧
      IsTwoCartesian vR (schemeStackMap iR) r vC ∧
      IsTwoCartesian vZ (schemeStackMap (jL ≫ iL)) (σ.vcomp l) vC := by
  intro T d
  let z : CoGrothendieck D.toSchPseudofunctor := ⟨T,fib[d,⟨op T⟩].obj ⟨⟨𝟙 T⟩⟩⟩
  obtain ⟨U,X,Y,P,u,x,y,p,a,b,i,j,f,g,h,et,sur,ca,cb,ci,cj,po,ax,ip,jp,hf,hg,hh,hi,hj,ha⟩ :=
    nodeChartUnion (H.glue z)
  obtain ⟨V⟩ := nodeChartRepresent m γ d u p h hh
  obtain ⟨L⟩ := nodeChartRepresent m₁ a₁ d u x f hf
  obtain ⟨R⟩ := nodeChartRepresent m₂ a₂ d u y g hg
  have hl := nodeChartLeg m₁ a₁ d u x f L m γ V i l overL (fun w => (H.glue w).left)
    H.left_comm left_point hh ip hi
  have hr := nodeChartLeg m₂ a₂ d u y g R m γ V j r overR (fun w => (H.glue w).right)
    H.right_comm right_point hh jp hj
  have hσ := nodeChartMark m₁ a₁ d u x f L i₁ a σ sectionL left_mark hf ax ha
  have hn := isTwoCartesian_paste_top hσ hl
  rw [← schemeStackMap_comp_eq] at hn
  obtain ⟨v,ve,vs,⟨e'⟩⟩ := nodeChartAtlas π(γ,q) d u p V.v (isTwoCartesian_of_withCell V.cart)
  exact ⟨P,X,Y,U,v,a,b,i,j,L.v,R.v,(schemeStackMap u).vcomp d,ve,vs,ca,cb,ci,cj,po,
    isTwoCartesian_of_iso_bottom e'.symm hl, isTwoCartesian_of_iso_bottom e'.symm hr,
    isTwoCartesian_of_iso_bottom e'.symm hn⟩

end HodgeAtoms.Stack
