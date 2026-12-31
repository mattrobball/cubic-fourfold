module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_carries
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_vertical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_total_map_helpers
public import HodgeAtoms.Nodes.def.chow.refined_gysin_flat_helpers.lift_with_cells
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_curve
open CategoryTheory.Pseudofunctor (CoGrothendieck)

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
variable {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
  {e : OneNodeMarks i₁ i₂ ≃ Fin k} {T₁ : PrestableTheory Y n₁ β₁} {T₂ : PrestableTheory Y n₂ β₂}
  {T : PrestableTheory Y k β} {D : StackOver (Spec (.of ℂ))}
  {γ : StackOver.Hom D T.base} {a₁ : StackOver.Hom D T₁.base} {a₂ : StackOver.Hom D T₂.base}

local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "at(" f "," z ")" => (CoGrothendieck.map (Over.Hom.left f)).obj z
/-- The point on the glued curve carried by the first section is the image
of the first marking, under the given identification of the stable curves. -/
theorem nodeGluedMark {Q : StackOver (Spec (.of ℂ))} {x : StackOver.Hom Q M(Y,n₁,β₁)}
    {y : StackOver.Hom Q M(Y,n₂,β₂)} {g : StackOver.Hom Q M(Y,k,β)} {q : StackOver.Hom Q D}
    (μ : T.CurveModel) (μ₁ : T₁.CurveModel) (μ₂ : T₂.CurveModel)
    (G : OneNodeCutGluing Y i₁ i₂ e x y g)
    (H : OneNodeCurveCutGluing (F := D.X.toSchPseudofunctor) i₁ i₂ e
      (Pseudofunctor.StrongTrans.vcomp a₁.left μ₁.b) (Pseudofunctor.StrongTrans.vcomp a₂.left μ₂.b)
      (Pseudofunctor.StrongTrans.vcomp γ.left μ.b))
    (e₁ : Cell(Q.X, T₁.B; x.left.vcomp T₁.p, q.left.vcomp a₁.left))
    (e₂ : Cell(Q.X, T₂.B; y.left.vcomp T₂.p, q.left.vcomp a₂.left))
    (c : Cell(Q.X, T.B; g.left.vcomp T.p, q.left.vcomp γ.left)) (hc : IsGluedCell μ μ₁ μ₂ G H e₁ e₂ c)
    (N : OneNodeFamily (pulledCurves γ.left T.q) (pulledCurves a₁.left T₁.q) (pulledCurves a₂.left T₂.q))
    (hn : N.IsGluingOf (m := μ.toCurveStackModel) (m₁ := μ₁.toCurveStackModel) (m₂ := μ₂.toCurveStackModel) H)
    (S : Scheme.{0}) (z : Q.X.toSchPseudofunctor.obj ⟨op S⟩) :
    let t := LocallyDiscrete.mk (op S)
    let w := CoGrothendieck.mk S z
    let d := fib[q.left,t].obj z
    let v := fib[N.s,t].obj d
    (μ.point γ.left S (fib[N.l,t].obj v)).hom ≫
      (μ.familyMap (fib[γ.left,t].map (cellAt N.overL.inv t v ≫ cellAt N.sectionL.inv t d))).hom =
    yoneda.map ((stableMapCurveMark i₁ at(x,w)).1 ≫ (G.glue w).left) ≫
      (μ.total at(g,w)).inv ≫ (μ.familyMap (cellAt c.hom t z)).hom := by
  intro t w d v
  let f := cellAt N.sectionL.inv t d
  have h := H.left_comm ((CoGrothendieck.ι D.X.toSchPseudofunctor S).map f)
  rw [coGrothendieck_map_ι_map, coGrothendieck_map_ι_map, markedCurveTotalMap_ι,
    markedCurveTotalMap_ι] at h
  have h₁ := congrArg InducedCategory.Hom.hom (hn.left_point S v)
  have h₂ := congrArg InducedCategory.Hom.hom (hn.left_mark S d)
  let u := fib[pulledCurves a₁.left T₁.q,t].obj v
  change (μ.point γ.left S (fib[N.l,t].obj v)).hom ≫
    (μ.familyMap (fib[γ.left,t].map (cellAt N.overL.inv t v))).hom =
    (μ₁.point a₁.left S v).hom ≫ (H.glue ⟨S,u⟩).left.left.hom at h₁
  change (H.glue ⟨S,u⟩).left.left.hom ≫ (μ.familyMap (fib[γ.left,t].map f)).hom =
    (μ₁.familyMap (fib[a₁.left,t].map f)).hom ≫ (H.glue at(q,w)).left.left.hom at h
  change (μ₁.point a₁.left S v).hom ≫ (μ₁.familyMap (fib[a₁.left,t].map f)).hom =
    ((μ₁.family (fib[a₁.left,t].obj d)).marking i₁).hom at h₂
  have hm : ((μ₁.family (fib[T₁.p,t].obj at(x,w).fiber)).marking i₁).hom ≫
      (μ₁.familyMap (cellAt e₁.hom t z)).hom =
      ((μ₁.family (fib[a₁.left,t].obj d)).marking i₁).hom :=
    familyHom_marking_hom (fib[μ₁.b,t].map (cellAt e₁.hom t z)) i₁
  rw [nodeFamilyMapComp, ← Category.assoc, h₁, Category.assoc, h, ← Category.assoc, h₂,
    ← hm, Category.assoc, yoneda.map_comp, Category.assoc, ← hc.left w]
  rw [← μ₁.total_mark, Category.assoc, Iso.hom_inv_id_assoc]
  rfl

end HodgeAtoms.Stack
