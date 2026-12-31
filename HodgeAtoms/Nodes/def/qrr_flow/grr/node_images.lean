module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp.api
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.mk
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp.iff.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial

public import HodgeAtoms.Nodes.«def».qrr_flow.grr.postcomp_slice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.connected_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_class
import HodgeAtoms.Nodes.«def».qrr_flow.grr.factor_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_curve
import HodgeAtoms.Nodes.«def».qrr_flow.grr.factor_degree
import HodgeAtoms.Nodes.«def».qrr_flow.grr.factor_gluing
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut
import HodgeAtoms.Nodes.«def».qrr_flow.grr.split_images
import HodgeAtoms.Nodes.«def».qrr_flow.grr.section_postcomp.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series_bulk_derivative.forget_curve.vertical_slice_iso
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "D(" Y "," n "," β ")" => (degreeStableMapProperty Y n β).fullsubcategory

variable {Y A : SmoothProjectiveComplexVariety} {β : H₂(Y)} {δ : H₂(A)}
  {n : ℕ} {j : Y.over ⟶ A.over}

local notation "pf(" j "," β ")" =>
  IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β

local notation "Fam(" Y "," n ")" =>
  Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor (SmoothProjectiveComplexVariety.structureMap Y) n)
local notation "val(" A "," P ")" =>
  (Pseudofunctor.CoGrothendieck.fiber P).of.obj.map ≫
    pullback.fst (SmoothProjectiveComplexVariety.structureMap A) (Pseudofunctor.CoGrothendieck.base P).hom
local notation "deg(" A "," n "," b "," P ")" =>
  (degreeStableMapProperty A n b).prop ⟨op (Pseudofunctor.CoGrothendieck.base P)⟩
    (Pseudofunctor.CoGrothendieck.fiber P)

local notation "obj(" X "," T ")" => (StackOver.X X).toSchPseudofunctor.obj ⟨op T⟩
local notation "app(" f "," T ")" => (Pseudofunctor.StrongTrans.app (Over.Hom.left f) ⟨op T⟩).toFunctor
local notation "family(" Y "," n "," b "," T "," w ")" =>
  (stableMapFamily Y n b).obj ⟨T,w⟩

local notation "d(" F "," n "," β "," s ")" => (actualStabilizationStableRange F n β s).2.val

/-- If a family with the extra point on a marked section lifts to a closed target, its stabilization lifts in the same degree. -/
theorem qrrSectionImage [AlgebraicGeometry.IsClosedImmersion j.left]
    (hy : β ≠ 0 ∨ 3 ≤ n) {ha : δ ≠ 0 ∨ 3 ≤ n} {i : Fin n}
    (s : ForgettingMarkedSection A n δ ha i)
    {p : StackOver.Hom M(Y,n,β) M(A,n,δ)}
    {q : StackOver.Hom M(Y,n+1,β) M(A,n+1,δ)}
    (hp : QrrFlowGRRPostcomp j p) (hq : QrrFlowGRRPostcomp j q)
    {T : Scheme.{0}} {w : obj(M(A,n,δ),T)}
    (h : app(q,T).essImage (app(s.hom,T).obj w)) : app(p,T).essImage w := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n+1) β
  have := degreeStableMapProperty_isClosed A n δ
  have := degreeStableMapProperty_isClosed A (n+1) δ
  obtain ⟨x,⟨c⟩⟩ := h
  obtain ⟨g,η,rfl⟩ := exists_inclFibre_obj_eq (F := D(Y,n+1,β)) x
  obtain ⟨t,χ,rfl⟩ := exists_inclFibre_obj_eq (F := D(A,n,δ)) w
  obtain ⟨ψ,⟨v⟩,⟨k⟩,_⟩ := qrrSectionSlice A n δ ha i s (Over.mk t) χ
  obtain ⟨ζ,hζ,⟨a⟩⟩ := qrrSlicePostcomp hq (Over.mk g) η
  let l := (eqToIso hζ.symm) ≪≫ c ≪≫ v
  have he : g = t := SliceExtension.g_eq_of_hom l.hom
  subst t
  let b := (inclFibre (F := D(A,n+1,δ)) T g).preimageIso l
  let e := (asIso b.hom.hom.iso.hom.hom).symm ≪≫ a
  let u := qrrPostcompTarget Y A j (Over.mk g)
  have : AlgebraicGeometry.IsClosedImmersion u := qrrPostcompTarget_isClosedImmersion Y A j _
  obtain ⟨m,_,_⟩ := mixedForgetVertical_sliceIso Y A n β δ hy ha (Over.mk g) η ψ u
    (qrrPostcompTarget_snd Y A j (Over.mk g)) (asIso e.hom.curve.hom)
    e.hom.curve.hom_comp_toBase e.hom.curve.marking_comp_hom e.hom.hom_comp_map
  let ξ := (d(Y,n,β,hy).1.app ⟨op (Over.mk g)⟩).toFunctor.obj η
  exact ⟨SliceExtension.mk (F := D(Y,n,β)) g ξ,
    qrrFactorImage (j := j) (Over.mk g) ξ.obj χ.obj χ.property (k.symm ≪≫ m) ξ.property hp⟩

/-- Each connected family of ambient nodes over a stable map to the closed target has two branch lifts in degrees adding to the class of the stable map. -/
theorem qrrNodeImages [AlgebraicGeometry.IsClosedImmersion j.left]
    {stable : β ≠ 0 ∨ 3 ≤ n+1} {I : Finset (Fin n)} {a b : H₂(A)}
    (D : QrrFlowGRRNodeDatum Y A j n β stable I a b)
    {T : Scheme.{0}} [ConnectedSpace T] (w : obj(D.nodes,T)) :
    let v := app(StackOver.twoFibreProductSnd D.post D.node,T).obj w
    ∃ x y : H₂(Y), x+y = β ∧ pf(j,x) = a ∧ pf(j,y) = b ∧
      (x ≠ 0 ∨ 3 ≤ I.card+1) ∧
      (∀ f : StackOver.Hom M(Y,I.card+1,x) M(A,I.card+1,a),
        QrrFlowGRRPostcomp j f → app(f,T).essImage (app(D.left,T).obj v)) ∧
      (∀ g : StackOver.Hom M(Y,Iᶜ.card+2,y) M(A,Iᶜ.card+2,b),
        QrrFlowGRRPostcomp j g → app(g,T).essImage (app(D.right,T).obj v)) := by
  intro v
  let u := app(D.toWide,T).obj v
  obtain ⟨L⟩ := D.toWide_left
  obtain ⟨R⟩ := D.toWide_right
  obtain ⟨H⟩ := D.node_eq
  let key := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp H ⟨op T⟩)).app v
  obtain ⟨x,y,hxy,hx,hy,hl,hr⟩ := qrrSplitImages (app(D.wideLeft,T).obj u)
    (app(D.wideRight,T).obj u) (app(D.glue,T).obj u) (D.gluing.glue ⟨T,u⟩)
    D.isPost ⟨w.fst,⟨w.iso ≪≫ key.symm⟩⟩
  have hs : x ≠ 0 ∨ 3 ≤ I.card+1 := by
    rcases D.stableLeft with h|h
    · exact Or.inl fun hz => h (hx.symm.trans (by rw [hz, map_zero]))
    · exact Or.inr h
  refine ⟨x,y,hxy,hx,hy,hs,?_,?_⟩
  · intro f hf
    obtain ⟨q,hq⟩ : ∃ q : StackOver.Hom M(Y,I.card+2,x) M(A,I.card+2,a), QrrFlowGRRPostcomp j q := by
      rw [← hx]
      exact qrrFlowGRRPostcomp_exists Y A j _ x
    obtain ⟨z,⟨c⟩⟩ := hl q hq
    exact qrrSectionImage hs D.sec hf hq ⟨z,⟨c ≪≫
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp L ⟨op T⟩)).app v⟩⟩
  · intro f hf
    obtain ⟨z,⟨c⟩⟩ := hr f hf
    exact ⟨z,⟨c ≪≫ (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp R ⟨op T⟩)).app v⟩⟩

end HodgeAtoms
