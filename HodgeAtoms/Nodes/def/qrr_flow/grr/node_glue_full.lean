module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_gluing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.smoothing_target.fibre_degree
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_closed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_arrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.family_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_test
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_proper
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.fibre_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty_isClosed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_basic_geometry_nonconstant
public import HodgeAtoms.Nodes.«def».stack_layer.special_point_count
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_condition_iff
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.genus_zero_special_point_sum
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_euler_degree_sum_normalizations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_glue_prestable.pushout_basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_projective_factorization.polarization_power_embedding
import HodgeAtoms.Nodes.«def».curve_gluing.section_gluing_base_change.pushout_of_sections
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.CycleClassFacet
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut_iso
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_family
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_lift
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_node
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_pieces
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_vertical
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_vertical_map
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_restrict
public noncomputable section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack

set_option backward.isDefEq.respectTransparency false

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))


local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "B₀" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "ev(" Y "," n "," β "," i ")" =>
  ((evaluationProductMorphism Y n β).left ≫
    schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i) :
      (stableMapDMRealization Y n β).X.toSchPseudofunctor ⟶
      (schemeStack (SmoothProjectiveComplexVariety.over Y).left).toSchPseudofunctor)
local notation "fam(" f "," Y "," n "," β ")" =>
  Pseudofunctor.CoGrothendieck.map (Over.Hom.left f) ⋙ stableMapFamily Y n β


open Opposite
set_option quotPrecheck false in
local notation "Fam(" p "," m ")" => Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor p m)

set_option quotPrecheck false in
local notation "inc(" X "," T ")" => Pseudofunctor.CoGrothendieck.ι (StackOver.X X).toSchPseudofunctor T
open HilbertGraph
theorem qrrVerticalBase {X Y Z W : Over B₀} (a : X ≅ Y) (b : Z ≅ W) (t : Y ⟶ W)
    (ha : ∃ e, a.hom.left = eqToHom e) (hb : ∃ e, b.hom.left = eqToHom e)
    (ht : ∃ e, t.left = eqToHom e) :
    ∃ e, (a.hom ≫ t ≫ b.inv).left = eqToHom e := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  obtain ⟨k, hk⟩ := ht
  have bi : b.inv.left = eqToHom j.symm := by
    have h' : b.inv.left ≫ b.hom.left = 𝟙 _ := congrArg (·.left) b.inv_hom_id
    rw [hj] at h'
    apply (cancel_mono (eqToHom j)).mp
    rw [h', eqToHom_trans, eqToHom_refl]
  refine ⟨i.trans (k.trans j.symm), ?_⟩
  change a.hom.left ≫ t.left ≫ b.inv.left = _
  rw [hi, hk, bi, eqToHom_trans, eqToHom_trans]

set_option quotPrecheck false in
local notation "appT(" p "," T ")" => ((Over.Hom.left p).app ⟨op T⟩).toFunctor
universe u v w z
theorem qrrVerticalImage {C : Type u} {D : Type v} [Category.{w} C] [Category.{z} D]
    (V : C ⥤ D) {x y : C} (h : x ⟶ y) [IsIso h] :
    ∃ f : V.obj x ≅ V.obj y, f.hom = V.map h :=
  ⟨V.mapIso (asIso h), rfl⟩

theorem qrrVerticalHom (A : SmoothProjectiveComplexVariety) {U : StackOver B₀}
    {n : ℕ} {d : H₂(A)} (p : StackOver.Hom U M(A,n,d)) (T : Scheme.{0})
    (x y : U.X.toSchPseudofunctor.obj ⟨op T⟩) :
    let P := appT(p,T)
    let V := fam(p,A,n,d)
    let z := inc(U,T).obj x
    let w := inc(U,T).obj y
    let m := fun t : x ⟶ y => V.map (inc(U,T).map t)
    (∀ t, ∃ e, (m t).base.left = eqToHom e) ∧
    (∀ t t', m t = m t' ↔ P.map t = P.map t') ∧
    (∀ f : V.obj z ⟶ V.obj w, (∃ e, f.base.left = eqToHom e) →
      ∃ h : P.obj x ⟶ P.obj y, ∀ t : x ⟶ y, P.map t = h → m t = f) ∧
    ∀ h : P.obj x ⟶ P.obj y, ∃ f : V.obj z ≅ V.obj w,
      (∃ e, f.hom.base.left = eqToHom e) ∧ ∀ t : x ⟶ y, m t = f.hom → P.map t = h := by
  obtain ⟨hf, hm⟩ := qrrStableMapFamilyFullyFaithful A n d
  let P := appT(p,T)
  let V := inc(M(A,n,d),T) ⋙ stableMapFamily A n d
  obtain ⟨inj, base, surj⟩ := qrrFamilyVertical A n d T (P.obj x) (P.obj y)
  have comm (t : x ⟶ y) :
      fam(p,A,n,d).map (inc(U,T).map t) = V.map (P.map t) :=
    congrArg (stableMapFamily A n d).map (qrrFamilyVerticalMap p T t)
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    rw [comm]
    exact base (P.map t)
  · intro t t'
    rw [comm, comm]
    exact inj.eq_iff
  · intro f e
    obtain ⟨h, hh⟩ := surj f e
    exact ⟨h, fun t ht => (comm t).trans ((congrArg V.map ht).trans hh)⟩
  · intro h
    obtain ⟨f, hf⟩ := qrrVerticalImage V h
    exact ⟨f, (by rw [hf]; exact base h), fun t ht => inj ((comm t).symm.trans (ht.trans hf))⟩

theorem qrrGluedPieces
    (A : SmoothProjectiveComplexVariety) {n₁ n₂ k : ℕ} (i₁ : Fin n₁) (i₂ : Fin n₂) (e : OneNodeMarks i₁ i₂ ≃ Fin k)
    (hl : 2 ≤ n₁) (hr : 2 ≤ n₂)
    (d₁ d₂ d : H₂(A)) (hd : d₁ + d₂ = d)
    (U : StackOver B₀)
    (a : StackOver.Hom U M(A,n₁,d₁)) (b : StackOver.Hom U M(A,n₂,d₂))
    (cart : IsTwoCartesian a.left b.left ev(A,n₁,d₁,i₁) ev(A,n₂,d₂,i₂))
    (ι : StackOver.Hom U M(A,k,d))
    (G : OneNodeCutGluing A i₁ i₂ e a b ι)
    (T : Scheme.{0}) (x y : U.X.toSchPseudofunctor.obj ⟨op T⟩)
    (f : fam(ι,A,k,d).obj (inc(U,T).obj x) ≅ fam(ι,A,k,d).obj (inc(U,T).obj y))
    (hf : ∃ h, f.hom.base.left = eqToHom h) :
    let z := inc(U,T).obj x
    let w := inc(U,T).obj y
    ∃ (s : fam(a,A,n₁,d₁).obj z ⟶ fam(a,A,n₁,d₁).obj w)
      (t : fam(b,A,n₂,d₂).obj z ⟶ fam(b,A,n₂,d₂).obj w),
      (∃ h, s.base.left = eqToHom h) ∧ (∃ h, t.base.left = eqToHom h) ∧
      markedMapCurveMap s ≫ (G.glue w).left = (G.glue z).left ≫ markedMapCurveMap f.hom ∧
      markedMapCurveMap t ≫ (G.glue w).right = (G.glue z).right ≫ markedMapCurveMap f.hom := by
  let z := inc(U,T).obj x
  let w := inc(U,T).obj y
  obtain ⟨l, r, hl', hr'⟩ := qrrGluedIso A i₁ i₂ e hl hr d₁ d₂ d hd U a b cart ι G T x y f hf
  have hn := qrrGluedNode (G.glue z) (G.glue w) f l r hl' hr'
  obtain ⟨⟨u, hu, eu⟩, ⟨v, hv, ev⟩⟩ := qrrGluedLeftArrow (G.glue z) (G.glue w) f l r hl' hr' hn

  refine ⟨u, v, ?_, ?_, ?_, ?_⟩
  · rw [hu]; exact qrrVerticalBase _ _ _ (G.baseLeft z) (G.baseLeft w) hf
  · rw [hv]; exact qrrVerticalBase _ _ _ (G.baseRight z) (G.baseRight w) hf
  · exact (congrArg (· ≫ (G.glue w).left) eu).trans hl'
  · exact (congrArg (· ≫ (G.glue w).right) ev).trans hr'

/-- For two branches each carrying a surviving label, gluing is fully faithful on fibres of the matching product. -/
theorem qrrGluedVertical     (A : SmoothProjectiveComplexVariety) {n₁ n₂ k : ℕ} (i₁ : Fin n₁) (i₂ : Fin n₂) (e : OneNodeMarks i₁ i₂ ≃ Fin k)
    (hl : 2 ≤ n₁) (hr : 2 ≤ n₂)
    (d₁ d₂ d : H₂(A)) (hd : d₁ + d₂ = d)
    (U : StackOver B₀)
    (a : StackOver.Hom U M(A,n₁,d₁)) (b : StackOver.Hom U M(A,n₂,d₂))
    (cart : IsTwoCartesian a.left b.left ev(A,n₁,d₁,i₁) ev(A,n₂,d₂,i₂))
    (ι : StackOver.Hom U M(A,k,d))
    (G : OneNodeCutGluing A i₁ i₂ e a b ι)
    (T : Scheme.{0}) :
    (ι.left.app ⟨op T⟩).toFunctor.Full ∧ (ι.left.app ⟨op T⟩).toFunctor.Faithful := by
  constructor
  · constructor
    intro x y h
    obtain ⟨f, hf, he⟩ := (qrrVerticalHom A ι T x y).2.2.2 h
    obtain ⟨u, v, hu, hv, lu, rv⟩ := qrrGluedPieces A i₁ i₂ e hl hr d₁ d₂ d hd U a b cart ι G T x y f hf
    obtain ⟨s, hs⟩ := (qrrVerticalHom A a T x y).2.2.1 u hu
    obtain ⟨t, ht⟩ := (qrrVerticalHom A b T x y).2.2.1 v hv
    obtain ⟨p, ⟨ps, pt⟩, _⟩ := qrrMatchingLift cart T x y s t
    refine ⟨p, he p ?_⟩
    apply qrrGluedFull (G.glue (inc(U,T).obj x))
    · apply Over.OverMorphism.ext
      exact ((qrrVerticalHom A ι T x y).1 p).choose_spec.trans hf.choose_spec.symm
    · exact (G.left_comm _).trans ((congrArg (fun w => markedMapCurveMap w ≫
        (G.glue (inc(U,T).obj y)).left) (hs p ps)).trans lu)
    · exact (G.right_comm _).trans ((congrArg (fun w => markedMapCurveMap w ≫
        (G.glue (inc(U,T).obj y)).right) (ht p pt)).trans rv)
  · constructor
    intro x y p q hp
    have h := ((qrrVerticalHom A ι T x y).2.1 p q).mpr hp
    have hL := G.left_comm (inc(U,T).map p)
    have hR := G.right_comm (inc(U,T).map p)
    dsimp only at h
    rw [h] at hL hR
    obtain ⟨l, r⟩ := qrrGluedFaithful (G.glue (inc(U,T).obj x)) (G.glue (inc(U,T).obj y))
      _ _ _ _ _ (Over.OverMorphism.ext (((qrrVerticalHom A a T x y).1 p).choose_spec.trans ((qrrVerticalHom A a T x y).1 q).choose_spec.symm)) (Over.OverMorphism.ext (((qrrVerticalHom A b T x y).1 p).choose_spec.trans ((qrrVerticalHom A b T x y).1 q).choose_spec.symm))
      hL (G.left_comm _) hR (G.right_comm _)
    exact (qrrMatchingLift cart T x y (appT(a,T).map q) (appT(b,T).map q)).unique
      ⟨((qrrVerticalHom A a T x y).2.1 p q).mp l,
       ((qrrVerticalHom A b T x y).2.1 p q).mp r⟩ ⟨rfl, rfl⟩

end HodgeAtoms
