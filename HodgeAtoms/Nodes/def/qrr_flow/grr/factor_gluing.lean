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

/-- A factor of the value morphism through a closed target gives a marked map on the same curve, with the prescribed postcomposition. -/
theorem qrrFactorMap (j : Y.over ⟶ A.over) [AlgebraicGeometry.IsClosedImmersion j.left]
    (T : Over B₀) (η : MarkedMapObject A.structureMap T.hom n) (μ : η.of.obj.curve.total ⟶ Y.scheme)
    (hμ : μ ≫ j.left = η.of.obj.map ≫ pullback.fst A.structureMap T.hom) :
    ∃ m : η.of.obj.curve.total ⟶ pullback Y.structureMap T.hom,
      ∃ hm : m ≫ pullback.snd Y.structureMap T.hom = η.of.obj.curve.toBase,
      m ≫ pullback.fst Y.structureMap T.hom = μ ∧
      Nonempty (η.of.obj ≅ (PrestableMap.mk η.of.obj.curve m hm).postcomp
        (qrrPostcompTarget Y A j T) (qrrPostcompTarget_snd Y A j T)) := by
  have hw : μ ≫ Y.structureMap = η.of.obj.curve.toBase ≫ T.hom := by
    rw [show Y.structureMap = j.left ≫ A.structureMap from j.w.symm, ← Category.assoc, hμ,
      Category.assoc, pullback.condition, ← Category.assoc, η.of.obj.w]
  let m := pullback.lift μ η.of.obj.curve.toBase hw
  have hm : m ≫ pullback.snd Y.structureMap T.hom = η.of.obj.curve.toBase := pullback.lift_snd _ _ _
  have h : m ≫ pullback.fst Y.structureMap T.hom = μ := pullback.lift_fst _ _ _
  refine ⟨m,hm,h,qrrPostcompCurveIso j T _ _ (Iso.refl _) (Category.id_comp _)
    (fun i => Category.comp_id _) ?_⟩
  change 𝟙 _ ≫ η.of.obj.map ≫ pullback.fst A.structureMap T.hom = m ≫ pullback.fst Y.structureMap T.hom ≫ j.left
  rw [Category.id_comp, ← Category.assoc, h,hμ]

/-- When a glued stable family on a connected base factors through a closed target, both branches factor through it with pushed degrees as prescribed, and their source degrees add to that of the lifted family. -/
theorem qrrSplitClasses (j : Y.over ⟶ A.over) [AlgebraicGeometry.IsClosedImmersion j.left]
    {m k : ℕ} {i : Fin n} {l : Fin m} {e : OneNodeMarks i l ≃ Fin k}
    {P : Fam(A,n)} {Q : Fam(A,m)} {R : Fam(A,k)} (G : OneNodeGlued i l e P Q R)
    [ConnectedSpace P.base.left] [ConnectedSpace Q.base.left] [ConnectedSpace R.base.left]
    {a b c : H₂(A)} (hP : deg(A,n,a,P)) (hQ : deg(A,m,b,Q)) (hR : deg(A,k,c,R))
    (μ : R.fiber.of.obj.curve.total ⟶ Y.scheme) (hμ : μ ≫ j.left = val(A,R)) :
    ∃ (x y : H₂(Y)) (p : MarkedMapObject Y.structureMap P.base.hom n)
      (q : MarkedMapObject Y.structureMap Q.base.hom m)
      (r : MarkedMapObject Y.structureMap R.base.hom k),
      pf(j,x) = a ∧ pf(j,y) = b ∧
      (degreeStableMapProperty Y n x).prop ⟨op P.base⟩ p ∧
      (degreeStableMapProperty Y m y).prop ⟨op Q.base⟩ q ∧
      (degreeStableMapProperty Y k (x+y)).prop ⟨op R.base⟩ r ∧
      Nonempty (P.fiber.of.obj ≅ p.of.obj.postcomp (qrrPostcompTarget Y A j P.base)
        (qrrPostcompTarget_snd Y A j P.base)) ∧
      Nonempty (Q.fiber.of.obj ≅ q.of.obj.postcomp (qrrPostcompTarget Y A j Q.base)
        (qrrPostcompTarget_snd Y A j Q.base)) ∧
      Nonempty (R.fiber.of.obj ≅ r.of.obj.postcomp (qrrPostcompTarget Y A j R.base)
        (qrrPostcompTarget_snd Y A j R.base)) := by
  obtain ⟨α,hα,vα,⟨eα⟩⟩ := qrrFactorMap j P.base P.fiber (G.left ≫ μ)
    (by rw [Category.assoc,hμ,G.left_map])
  obtain ⟨ρ,hρ,vρ,⟨eρ⟩⟩ := qrrFactorMap j Q.base Q.fiber (G.right ≫ μ)
    (by rw [Category.assoc,hμ,G.right_map])
  obtain ⟨σ,hσ,vσ,⟨eσ⟩⟩ := qrrFactorMap j R.base R.fiber μ hμ
  let p : MarkedMapObject Y.structureMap P.base.hom n :=
    ⟨⟨⟨P.fiber.of.obj.curve,α,hα⟩,P.fiber.of.property⟩⟩
  let q : MarkedMapObject Y.structureMap Q.base.hom m :=
    ⟨⟨⟨Q.fiber.of.obj.curve,ρ,hρ⟩,Q.fiber.of.property⟩⟩
  let r : MarkedMapObject Y.structureMap R.base.hom k :=
    ⟨⟨⟨R.fiber.of.obj.curve,σ,hσ⟩,R.fiber.of.property⟩⟩
  obtain ⟨x,hx⟩ := qrrFactorStable (j := j) P.base p _ hP eα
  obtain ⟨y,hy⟩ := qrrFactorStable (j := j) Q.base q _ hQ eρ
  obtain ⟨z,hz⟩ := qrrFactorStable (j := j) R.base r _ hR eσ
  let g : OneNodeGlued i l e (⟨P.base,p⟩ : Fam(Y,n)) (⟨Q.base,q⟩ : Fam(Y,m)) (⟨R.base,r⟩ : Fam(Y,k)) :=
    ⟨G.baseLeft,G.baseRight,G.left,G.right,G.isPushout,G.left_base,G.right_base,
      (congrArg (G.left ≫ ·) vσ).trans vα.symm, (congrArg (G.right ≫ ·) vσ).trans vρ.symm,
      G.left_mark,G.right_mark⟩
  have hsum : x + y = z := g.class_add (Y := Y) hx hy hz
  subst z
  exact ⟨x,y,p,q,r,qrrFactorDegree (j := j) P.base p _ hP eα hx,
    qrrFactorDegree (j := j) Q.base q _ hQ eρ hy,hx,hy,hz,⟨eα⟩,⟨eρ⟩,⟨eσ⟩⟩

end HodgeAtoms
