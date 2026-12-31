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

/-- An object in the essential image of postcomposition has a value morphism factoring through the given closed embedding. -/
theorem qrrAmbientLift [AlgebraicGeometry.IsClosedImmersion j.left]
    {p : StackOver.Hom M(Y,n,β) M(A,n,δ)} (hp : QrrFlowGRRPostcomp j p)
    {T : Scheme.{0}} {w : obj(M(A,n,δ),T)} (h : app(p,T).essImage w) :
    let R := family(A,n,δ,T,w)
    ∃ μ : R.fiber.of.obj.curve.total ⟶ Y.scheme, μ ≫ j.left = val(A,R) := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed A n δ
  obtain ⟨x,⟨i⟩⟩ := h
  obtain ⟨g,ξ,rfl⟩ := exists_inclFibre_obj_eq (F := D(Y,n,β)) x
  obtain ⟨t,η,rfl⟩ := exists_inclFibre_obj_eq (F := D(A,n,δ)) w
  obtain ⟨ζ,hζ,⟨a⟩⟩ := qrrSlicePostcomp hp (Over.mk g) ξ
  let l := (eqToIso hζ.symm) ≪≫ i
  have he : g = t := SliceExtension.g_eq_of_hom l.hom
  subst t
  let b := (inclFibre (F := D(A,n,δ)) T g).preimageIso l
  let k := (asIso b.hom.hom.iso.hom.hom).symm ≪≫ a
  refine ⟨k.hom.curve.hom ≫ ξ.obj.of.obj.map ≫ pullback.fst Y.structureMap g,?_⟩
  change _ = η.obj.of.obj.map ≫ pullback.fst A.structureMap g
  have eq := congrArg (· ≫ pullback.fst A.structureMap g) k.hom.hom_comp_map
  rw [PrestableMap.postcomp_map, Category.assoc, Category.assoc] at eq
  have h := congrArg (fun t => k.hom.curve.hom ≫ ξ.obj.of.obj.map ≫ t)
    (qrrPostcompTarget_fst Y A j (Over.mk g))
  simp only [Category.assoc]
  exact h.symm.trans eq

/-- A lifted family determines the ambient degree, and every postcomposition for those degrees contains the ambient object in its essential image. -/
theorem qrrFactorTotal [AlgebraicGeometry.IsClosedImmersion j.left]
    {T : Scheme.{0}} [ConnectedSpace T] {w : obj(M(A,n,δ),T)}
    (ξ : MarkedMapObject Y.structureMap family(A,n,δ,T,w).base.hom n)
    (hξ : (degreeStableMapProperty Y n β).prop ⟨op family(A,n,δ,T,w).base⟩ ξ)
    (e : family(A,n,δ,T,w).fiber.of.obj ≅ ξ.of.obj.postcomp
      (qrrPostcompTarget Y A j family(A,n,δ,T,w).base)
      (qrrPostcompTarget_snd Y A j family(A,n,δ,T,w).base)) :
    pf(j,β) = δ ∧ ∀ p : StackOver.Hom M(Y,n,β) M(A,n,δ),
      QrrFlowGRRPostcomp j p → app(p,T).essImage w := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed A n δ
  obtain ⟨g,η,rfl⟩ := exists_inclFibre_obj_eq (F := D(A,n,δ)) w
  have : ConnectedSpace (Over.mk g).left := inferInstanceAs (ConnectedSpace T)
  refine ⟨qrrFactorDegree (j := j) (Over.mk g) ξ η.obj η.property e hξ, fun p hp => ?_⟩
  exact ⟨SliceExtension.mk (F := D(Y,n,β)) g ⟨ξ,hξ⟩,
    qrrFactorImage (j := j) (Over.mk g) ξ η.obj η.property e hξ hp⟩

/-- If a glued stable family over a connected scheme belongs to the image of postcomposition, the two pieces belong to the images in degrees adding to the prescribed source degree. -/
theorem qrrSplitImages [AlgebraicGeometry.IsClosedImmersion j.left]
    {T : Scheme.{0}} [ConnectedSpace T]
    {m k : ℕ} {i : Fin n} {l : Fin m} {e : OneNodeMarks i l ≃ Fin k} {a b : H₂(A)}
    (u : obj(M(A,n,a),T)) (v : obj(M(A,m,b),T)) (w : obj(M(A,k,δ),T))
    (G : OneNodeGlued i l e family(A,n,a,T,u) family(A,m,b,T,v) family(A,k,δ,T,w))
    {p : StackOver.Hom M(Y,k,β) M(A,k,δ)} (hp : QrrFlowGRRPostcomp j p)
    (hw : app(p,T).essImage w) :
    ∃ x y : H₂(Y), x+y = β ∧ pf(j,x) = a ∧ pf(j,y) = b ∧
      (∀ f : StackOver.Hom M(Y,n,x) M(A,n,a), QrrFlowGRRPostcomp j f → app(f,T).essImage u) ∧
      (∀ g : StackOver.Hom M(Y,m,y) M(A,m,b), QrrFlowGRRPostcomp j g → app(g,T).essImage v) := by
  have conn (s : ℕ) (c : H₂(A)) (z : obj(M(A,s,c),T)) :
      ConnectedSpace family(A,s,c,T,z).base.left := by
    rw [stableMapFamily_base]
    exact inferInstanceAs (ConnectedSpace T)
  have deg' (s : ℕ) (c : H₂(A)) (z : obj(M(A,s,c),T)) :
      deg(A,s,c,family(A,s,c,T,z)) := by
    have := degreeStableMapProperty_isClosed A s c
    exact z.1.fiber.property
  have := conn n a u
  have := conn m b v
  have := conn k δ w
  obtain ⟨μ,hμ⟩ := qrrAmbientLift hp hw
  obtain ⟨x,y,P,Q,R,hx,hy,hP,hQ,hR,⟨eP⟩,⟨eQ⟩,⟨eR⟩⟩ :=
    qrrSplitClasses j G (deg' _ _ u) (deg' _ _ v) (deg' _ _ w) μ hμ
  refine ⟨x,y,?_,hx,hy,(qrrFactorTotal (j := j) (w := u) P hP eP).2,
    (qrrFactorTotal (j := j) (w := v) Q hQ eQ).2⟩
  obtain ⟨hxy,h⟩ := qrrFactorTotal (j := j) (w := w) R hR eR
  subst δ
  obtain ⟨q,hq⟩ := qrrFlowGRRPostcomp_exists Y A j k (x+y)
  obtain ⟨z,⟨i⟩⟩ := h q hq
  obtain ⟨z',⟨i'⟩⟩ := hw
  exact qrrPostcompDegree hq hp z z' (i ≪≫ i'.symm)

end HodgeAtoms
