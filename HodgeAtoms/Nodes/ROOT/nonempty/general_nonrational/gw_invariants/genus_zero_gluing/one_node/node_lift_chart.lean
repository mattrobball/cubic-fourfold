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

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_carries
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_lift_pushout
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.triple_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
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

theorem nodalLiftChartPullback {T U : Scheme.{0}} {n : ℕ} {A : MarkedCurveFamily T n}
    {u : U ⟶ T} {X : PointedPrestableFamily U n}
    {c : pullback A.space.hom.hom (yoneda.map u) ≅ yoneda.obj X.total} (h : IsCurveChart A u X c) :
    IsPullback (c.inv ≫ pullback.fst _ _) (yoneda.map X.toBase) A.space.hom.hom (yoneda.map u) :=
  (IsPullback.of_hasPullback _ _).of_iso c (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by simpa using h.toBase.symm) (by simp) (by simp)

theorem nodalSingularChart {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
    {e : OneNodeMarks i₁ i₂ ≃ Fin k} {B C B₁ C₁ B₂ C₂ D : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {q₁ : StackInGroupoids.Hom C₁ B₁} {q₂ : StackInGroupoids.Hom C₂ B₂}
    {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    {s₁ : StackInGroupoids.Hom B₁ (schemeStack (Spec (.of ℂ)))}
    {s₂ : StackInGroupoids.Hom B₂ (schemeStack (Spec (.of ℂ)))}
    {m : CurveStackModel k q s} {m₁ : CurveStackModel n₁ q₁ s₁} {m₂ : CurveStackModel n₂ q₂ s₂}
    {γ : StackInGroupoids.Hom D B} {a₁ : StackInGroupoids.Hom D B₁} {a₂ : StackInGroupoids.Hom D B₂}
    (N : OneNodeFamily (pulledCurves γ q) (pulledCurves a₁ q₁) (pulledCurves a₂ q₂))
    (H : OneNodeCurveCutGluing (F := D.toSchPseudofunctor) i₁ i₂ e
      (Pseudofunctor.StrongTrans.vcomp a₁ m₁.b) (Pseudofunctor.StrongTrans.vcomp a₂ m₂.b)
      (Pseudofunctor.StrongTrans.vcomp γ m.b))
    (gl : N.IsGluingOf (m := m) (m₁ := m₁) (m₂ := m₂) H)
    {T : Scheme.{0}} (d : StackInGroupoids.Hom (schemeStack T) D) (t : T) :
    ∃ (U X : Scheme.{0}) (u : U ⟶ T) (p : X ⟶ U) (j : U ⟶ X)
      (v : StackInGroupoids.Hom (schemeStack X) C) (w : StackInGroupoids.Hom (schemeStack U) B)
      (z : U) (fp : LocallyOfFinitePresentation p),
      u z = t ∧ j ≫ p = 𝟙 U ∧ j z ∉ p.smoothLocus ∧ IsTwoCartesian v (schemeStackMap p) q w ∧
      Nonempty (fib[v,⟨op U⟩].obj ⟨⟨j⟩⟩ ≅
        fib[(N.s.vcomp N.l).vcomp (TauCeti.Stack.twoFiberProduct.snd.{1,0} γ q),⟨op U⟩].obj
          (fib[d,⟨op U⟩].obj ⟨⟨u⟩⟩)) := by
  let z : CoGrothendieck D.toSchPseudofunctor := ⟨T,fib[d,⟨op T⟩].obj ⟨⟨𝟙 T⟩⟩⟩
  obtain ⟨V,hV⟩ := (H.glue z).etaleLocally
  have : Scheme.JointlySurjective Scheme.etalePrecoverage := by
    unfold Scheme.etalePrecoverage
    infer_instance
  obtain ⟨i,y,hy⟩ := V.exists_eq t
  obtain ⟨P,Q,R,c₁,c₂,c,l,r,⟨hc₁,hc₂,hc⟩,po,hl,_,hx,hy'⟩ := hV i
  have hleft := hc₁.map_toBase hc l hx
  have hright := hc₂.map_toBase hc r hy'
  have fp : LocallyOfFinitePresentation R.toBase := inferInstance
  have hn := nodalPushoutSingular (P := P) (Q := Q) (D := R) po hleft hright y
  have hh := nodalLiftChartPullback hc
  have hf := nodalLiftChartPullback hc₁
  obtain ⟨W⟩ := nodeChartRepresent m γ d (V.f i) R.toBase _ hh
  obtain ⟨L⟩ := nodeChartRepresent m₁ a₁ d (V.f i) P.toBase _ hf
  have hleg := nodeChartLeg m₁ a₁ d (V.f i) P.toBase _ L m γ W l N.l N.overL
    (fun w => (H.glue w).left) H.left_comm gl.left_point hh hleft hl
  have hmark := nodeChartMark m₁ a₁ d (V.f i) P.toBase _ L i₁ (P.marking i₁) N.s N.sectionL
    gl.left_mark hf (P.marking_comp_toBase i₁) (hc₁.marking i₁)
  have hs := isTwoCartesian_paste_top hmark hleg
  rw [← schemeStackMap_comp_eq] at hs
  obtain ⟨e'⟩ := nonempty_iso_of_isTwoCartesian hs
  let b := TauCeti.Stack.twoFiberProduct.snd.{1,0} γ q
  have hcart := isTwoCartesian_paste_left (isTwoCartesian_snd_fst γ q)
    (isTwoCartesian_of_withCell W.cart) rfl rfl
  refine ⟨V.X i, R.total, V.f i, R.toBase, P.marking i₁ ≫ l, W.v.vcomp b, _, y, fp,
    hy, ?_, hn, hcart, ?_⟩
  · rw [Category.assoc, hleft, P.marking_comp_toBase]
  · have he := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e' ⟨op (V.X i)⟩)).app
      (show ULift.{1} (Discrete (V.X i ⟶ V.X i)) from ⟨⟨𝟙 _⟩⟩)
    change fib[N.s.vcomp N.l,⟨op (V.X i)⟩].obj
      (fib[d,⟨op (V.X i)⟩].obj ⟨⟨𝟙 _ ≫ V.f i⟩⟩) ≅
      fib[W.v,⟨op (V.X i)⟩].obj ⟨⟨𝟙 _ ≫ P.marking i₁ ≫ l⟩⟩ at he
    simp only [Category.id_comp] at he
    exact ⟨fib[b,⟨op (V.X i)⟩].mapIso he.symm⟩

end HodgeAtoms.Stack
