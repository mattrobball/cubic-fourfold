module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_carries
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation

public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension

public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic


import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_lift_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_lift_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_lift_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_point.scheme_map
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import TauCeti.AlgebraicGeometry.Curves.Node.Fiber
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.EtaleLocalizationStabilizerMembership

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
/-- The universal prestable curve of the theory `T`, over the complex numbers. -/
local notation "curves(" T ")" => (StackOver.mk (PrestableTheory.C T)
  (Pseudofunctor.StrongTrans.vcomp (PrestableTheory.q T) (StableMapRelativePOTData.b (PrestableTheory.theory T))) :
    StackOver (Spec (.of ℂ)))
/-- The curve over the stable maps, over the complex numbers. -/
local notation "curve(" U "," X ")" => (StackOver.mk (StableMapMarkedCotangentPresentation.U U)
  (Pseudofunctor.StrongTrans.vcomp (StableMapMarkedCotangentPresentation.π U) (StackOver.toBase X)) :
    StackOver (Spec (.of ℂ)))
/-- The node of the curves glued over `D`, as a map to the universal prestable curve. -/
local notation "node(" N "," γ "," T ")" => Pseudofunctor.StrongTrans.vcomp
  (Pseudofunctor.StrongTrans.vcomp (OneNodeFamily.s N) (OneNodeFamily.l N))
  (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (Over.Hom.left γ) (PrestableTheory.q T))

open CategoryTheory.Pseudofunctor (CoGrothendieck)
local notation "val(" f "," T "," x ")" =>
  (Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)).obj x

theorem nodalLift_of_singularChart
    {C M : StackOver (Spec (.of ℂ))} {π : StackOver.Hom C M} (A : GWSmoothingAmbient π)
    {F B : StackInGroupoids.{0}} {q : StackInGroupoids.Hom F B}
    {h : StackInGroupoids.Hom A.total.X F} {h₀ : StackInGroupoids.Hom A.base.X B}
    (sq : IsTwoCartesian h A.family.left q h₀)
    {K : Type} [Field K] [IsAlgClosed K] (o : A.total.X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩)
    (m : StackInGroupoids.Hom (schemeStack (Spec (.of K))) F)
    (e : val(h,Spec (.of K),o) ≅ val(m,Spec (.of K),⟨⟨𝟙 _⟩⟩))
    (chart : ∃ (U X : Scheme.{0}) (u : U ⟶ Spec (.of K)) (p : X ⟶ U) (j : U ⟶ X)
      (v : StackInGroupoids.Hom (schemeStack X) F) (w : StackInGroupoids.Hom (schemeStack U) B)
      (z : U) (_fp : LocallyOfFinitePresentation p),
      u z = IsLocalRing.closedPoint K ∧ j ≫ p = 𝟙 U ∧ j z ∉ p.smoothLocus ∧
      IsTwoCartesian v (schemeStackMap p) q w ∧
      Nonempty (val(v,U,⟨⟨j⟩⟩) ≅ val(m,U,⟨⟨u⟩⟩))) :
    ∃ y : A.nodes.X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩,
      Nonempty (val(A.inc.left,Spec (.of K),y) ≅ o) := by
  let W : Scheme.{0} := Spec (.of K)
  have hc : IsTwoCartesian A.chart.toCurve (schemeStackMap A.chart.family)
      A.family.left A.chart.toBase :=
    ⟨A.chart.cartesian.square, A.chart.cartesian.apex_eq,
      A.chart.cartesian.fst_heq, A.chart.cartesian.snd_heq⟩
  have hc' := isTwoCartesian_paste_left sq hc rfl rfl
  obtain ⟨c, _, hterm⟩ := hc.exists_terminal_arrow
  obtain ⟨r, hr⟩ := exists_chart_value A.chart.toBase A.etale A.covers K val(A.family.left,W,o)
  obtain ⟨γ, -⟩ := exists_schemePointObject_arrow_of_iso A.chart.toBase val(A.family.left,W,o) r hr
  obtain ⟨δ, _, _⟩ := (terminal_arrow_iff c).mp hterm (CoGrothendieck.mk W o) γ
  obtain ⟨i⟩ := nonempty_iso_of_arrow_schemePointObject A.chart.toCurve o δ
  let a := A.chart.toCurve.vcomp h
  have hi : val(m,W,⟨⟨𝟙 W⟩⟩) ≅ val((schemeStackMap δ.base).vcomp a,W,⟨⟨𝟙 W⟩⟩) := by
    change _ ≅ val(a,W,⟨⟨𝟙 W ≫ δ.base⟩⟩)
    rw [Category.id_comp]
    exact e.symm ≪≫ (h.app ⟨op W⟩).toFunctor.mapIso i
  obtain ⟨η, -⟩ := exists_cell_of_value_id m ((schemeStackMap δ.base).vcomp a) hi
  obtain ⟨U,X,u,p,j,v,w,z,fp,hz,hj,hn,hv,⟨ev⟩⟩ := chart
  have ep : val(v,U,⟨⟨j⟩⟩) ≅ val(a,U,⟨⟨u ≫ δ.base⟩⟩) :=
    ev ≪≫ (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η ⟨op U⟩)).app ⟨⟨u⟩⟩
  have := A.chart.prestable
  have : Flat A.chart.family :=
    ((atWorstNodalOfRelativeDimensionOne_iff_flat_and_fiberToSpecResidueField _).1
      PrestableFamily.atWorstNodalOfRelativeDimensionOne).1
  have := A.fp
  have sing := nodalSingularTransport hv hc' j hj (u ≫ δ.base) ⟨ep⟩ z hn
  rw [Scheme.Hom.comp_apply, hz] at sing
  have := A.closed
  obtain ⟨l,hl⟩ := Stacks.AlgebraicGeometry.exists_lift_of_immersion_of_isReduced
    A.inclusion δ.base (by
      rintro _ ⟨t, rfl⟩
      change δ.base t ∈ Set.range A.inclusion
      rw [A.singular, Subsingleton.elim t (IsLocalRing.closedPoint K)]
      exact sing)
  obtain ⟨y,⟨hy⟩⟩ := (nodalClosedTest A.nodeSquare δ.base).mpr ⟨l,hl⟩
  exact ⟨y, ⟨hy ≪≫ i.symm⟩⟩

variable {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
  {e : OneNodeMarks i₁ i₂ ≃ Fin k} {T₁ : PrestableTheory Y n₁ β₁} {T₂ : PrestableTheory Y n₂ β₂}
  {T : PrestableTheory Y k β} {D : StackOver (Spec (.of ℂ))}
  {γ : StackOver.Hom D T.base} {a₁ : StackOver.Hom D T₁.base} {a₂ : StackOver.Hom D T₂.base}

theorem nodalProjection_lifts (μ : T.CurveModel) (μ₁ : T₁.CurveModel) (μ₂ : T₂.CurveModel)
    (alg : IsAlgebraicStack D.X) (cart : IsTwoCartesian a₁.left a₂.left T₁.base.toBase T₂.base.toBase)
    (H : OneNodeCurveCutGluing (F := D.X.toSchPseudofunctor) i₁ i₂ e
      (Pseudofunctor.StrongTrans.vcomp a₁.left μ₁.b) (Pseudofunctor.StrongTrans.vcomp a₂.left μ₂.b)
      (Pseudofunctor.StrongTrans.vcomp γ.left μ.b))
    (N : OneNodeFamily (pulledCurves γ.left T.q) (pulledCurves a₁.left T₁.q) (pulledCurves a₂.left T₂.q))
    (gl : N.IsGluingOf (m := μ.toCurveStackModel) (m₁ := μ₁.toCurveStackModel) (m₂ := μ₂.toCurveStackModel) H)
    {C M : StackOver (Spec (.of ℂ))} {π : StackOver.Hom C M} (A : GWSmoothingAmbient π)
    (h : StackOver.Hom A.total curves(T)) (h₀ : StackOver.Hom A.base T.base)
    (sq : IsTwoCartesian h.left A.family.left T.q h₀.left)
    (hsm : IsRepresentableWith (HoldsViaSome @Smooth) h₀.left)
    (smh : IsRepresentableWith (HoldsViaSome @Smooth) h.left)
    (sm : IsSmoothOver (⟨twoFibreProductStack h.left node(N,γ,T),
      (TauCeti.Stack.twoFiberProduct.fst.{1,0} h.left node(N,γ,T)).vcomp A.total.toBase⟩ :
      StackOver (Spec (.of ℂ)))) (S : Scheme.{0})
    (x : (twoFibreProductStack h.left node(N,γ,T)).toSchPseudofunctor.obj ⟨op S⟩) :
    ∃ y : A.nodes.X.toSchPseudofunctor.obj ⟨op S⟩,
      Nonempty ((A.inc.left.app ⟨op S⟩).toFunctor.obj y ≅
        ((TauCeti.Stack.twoFiberProduct.fst.{1,0} h.left node(N,γ,T)).app ⟨op S⟩).toFunctor.obj x) := by
  let n := node(N,γ,T)
  let P : StackOver (Spec (.of ℂ)) :=
    ⟨twoFibreProductStack h.left n, (TauCeti.Stack.twoFiberProduct.fst.{1,0} h.left n).vcomp A.total.toBase⟩
  have hi := ((isStackRegularClosedImmersionOfCodimension_iff 2 A.inc.left).mp A.regular).1
  refine nodalLift_of_geometric (P := P) A.inc.left hi
    (TauCeti.Stack.twoFiberProduct.fst.{1,0} h.left n) sm ?_ S x
  intro K _ _ b
  let W : Scheme.{0} := Spec (.of K)
  let c : CategoricalPullback (h.left.app ⟨op W⟩).toFunctor (n.app ⟨op W⟩).toFunctor := b
  obtain ⟨_, d, ⟨hd⟩⟩ := exists_schemeOverStack_hom (Q := D) c.snd
  refine nodalLift_of_singularChart A sq c.fst (d.left.vcomp n)
    (c.iso ≪≫ (n.app ⟨op W⟩).toFunctor.mapIso hd.symm) ?_
  exact nodalSingularChart (m := μ.toCurveStackModel) (m₁ := μ₁.toCurveStackModel)
    (m₂ := μ₂.toCurveStackModel) N H gl d.left (IsLocalRing.closedPoint K)

end HodgeAtoms.Stack
