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
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut_ranges
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_fibre_leg
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_branch_degree
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_fiber_weight
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_geometric_cover
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_range_avoid
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_dense
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_factor
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_restrict
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_fiber_cut
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_fibre_square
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
theorem qrrFibreLift
    (A : SmoothProjectiveComplexVariety) {n m k : ℕ}
    {a : Fin n} {b : Fin m} {e : OneNodeMarks a b ≃ Fin k}
    {P : Fam(A.structureMap,n)} {Q : Fam(A.structureMap,m)} {D : Fam(A.structureMap,k)}
    {X : Fam(A.structureMap,k)} (g : OneNodeGlued a b e P Q D) (f : X ⟶ D)
    {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ X.base.left) :
    let t := s ≫ f.base.left
    let u := t ≫ g.baseLeft.inv.left
    let v := t ≫ g.baseRight.inv.left
    let C := (X.fiber.of.obj.pullback s).curve
    let P₀ := (P.fiber.of.obj.pullback u).curve
    let Q₀ := (Q.fiber.of.obj.pullback v).curve
    let π := pullback.fst X.fiber.of.obj.curve.toBase s
    let p := pullback.fst P.fiber.of.obj.curve.toBase u
    ∃ (l : P₀.total ⟶ C.total) (r : Q₀.total ⟶ C.total),
      QrrFibreCut P₀ Q₀ C a b e l r ∧
      Set.range l = (π ≫ markedMapCurveMap f) ⁻¹' Set.range g.left ∧
      Set.range r = (π ≫ markedMapCurveMap f) ⁻¹' Set.range g.right ∧
      l ≫ π ≫ markedMapCurveMap f = p ≫ g.left := by
  let t := s ≫ f.base.left
  let C := (X.fiber.of.obj.pullback s).curve
  let B := D.fiber.of.obj.curve
  let V := P.fiber.of.obj.curve
  let W := Q.fiber.of.obj.curve
  let π := pullback.fst X.fiber.of.obj.curve.toBase s ≫ markedMapCurveMap f
  let bl := (Over.forget _).mapIso g.baseLeft
  let br := (Over.forget _).mapIso g.baseRight
  obtain ⟨fc, fm, _⟩ := markedMapCurveMap_cartesian f
  have hc : IsPullback π C.toBase B.toBase t :=
    (IsPullback.of_hasPullback X.fiber.of.obj.curve.toBase s).paste_horiz fc
  have hm (j : Fin k) : C.marking j ≫ π = t ≫ B.marking j := by
    change (X.fiber.of.obj.curve.pullback s).marking j ≫ pullback.fst _ _ ≫ _ = (s ≫ _) ≫ _
    rw [← Category.assoc, PointedPrestableFamily.pullback_marking_fst, Category.assoc, fm, Category.assoc]
  obtain ⟨l, lf, ls, lr, lm⟩ := qrrFibreLeg V B C t bl g.left g.left_base π hc hm
  obtain ⟨r, rf, rs, rr, rm⟩ := qrrFibreLeg W B C t br g.right g.right_base π hc hm
  refine ⟨l, r, ⟨?_, ls, rs, fun z => lm _ _ (g.left_mark z),
    fun z => rm _ _ (g.right_mark z)⟩, lr, rr, lf⟩
  obtain ⟨⟨h₁,h₂⟩,hl,hr⟩ := g.closed
  have hs : (g.baseLeft.inv.left ≫ V.marking a) ≫ g.left ≫ B.toBase = 𝟙 _ := by
    rw [g.left_base, Category.assoc, ← Category.assoc (V.marking a),
      V.marking_comp_toBase, Category.id_comp]
    exact bl.inv_hom_id
  apply isPushout_sections_baseChange g.isPushout B.toBase t hs
    (qrrFibreSquare V.toBase B.toBase g.left bl g.left_base t)
    (qrrFibreSquare W.toBase B.toBase g.right br g.right_base t) hc _ _ _ _ lf ls rf rs
  · exact (V.pullback_marking_fst _ _).trans (Category.assoc _ _ _)
  · exact V.pullback_marking_snd _ _
  · exact (W.pullback_marking_fst _ _).trans (Category.assoc _ _ _)
  · exact W.pullback_marking_snd _ _


theorem qrrFibreComparison
    (A : SmoothProjectiveComplexVariety) {n m k : ℕ}
    {a : Fin n} {b : Fin m} {e : OneNodeMarks a b ≃ Fin k}
    {P P' : Fam(A.structureMap,n)} {Q Q' : Fam(A.structureMap,m)}
    {D D' : Fam(A.structureMap,k)} (g : OneNodeGlued a b e P Q D)
    (g' : OneNodeGlued a b e P' Q' D') (f : D ⟶ D')
    (hl : 2 ≤ n) (hr : 2 ≤ m) (d₁ d : H₂(A))
    (hp : (degreeStableMapProperty A n d₁).prop ⟨op P.base⟩ P.fiber)
    (hp' : (degreeStableMapProperty A n d₁).prop ⟨op P'.base⟩ P'.fiber)
    (hd : (degreeStableMapProperty A k d).prop ⟨op D.base⟩ D.fiber)
    (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ D.base.left) :
    let π := pullback.fst D.fiber.of.obj.curve.toBase s
    (π ⁻¹' Set.range g.left = π ⁻¹' ((markedMapCurveMap f) ⁻¹' Set.range g'.left)) ∧
    (π ⁻¹' Set.range g.right = π ⁻¹' ((markedMapCurveMap f) ⁻¹' Set.range g'.right)) := by
  obtain ⟨H, hH⟩ := exists_isVeryAmple_smoothProjectiveComplexVariety A
  obtain ⟨N, i, hi, _⟩ := isVeryAmple_exists_closedImmersion_standardProjectiveO1 A H hH
  let M := (InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2
  let π := pullback.fst D.fiber.of.obj.curve.toBase s
  let L := (InvertibleSheaf.pullback
    (π ≫ D.fiber.of.obj.map ≫ pullback.fst A.structureMap D.base.hom)).obj M
  obtain ⟨l, r, c, el, er, h⟩ := qrrFibreLift A g (𝟙 D) s
  obtain ⟨l', r', c', el', er', h'⟩ := qrrFibreLift A g' f s
  have hg (Z : Fam(A.structureMap,n)) (u : Spec (.of K) ⟶ Z.base.left) :
      Stack.GenusZero (Z.fiber.of.obj.pullback u).curve.toBase :=
    ((markedMapPull A.structureMap n
      (show Over.mk (u ≫ Z.base.hom) ⟶ Z.base from Over.homMk u)).obj Z.fiber).of.property
  have deg := qrrFibreBranchDegree A g (𝟙 D) s M l h
  have deg' := qrrFibreBranchDegree A g' f s M l' h'
  obtain ⟨d₀, h₀⟩ := qrrFiberDegreeFixed A n d₁ M
  have he := (deg.trans (h₀ P.base P.fiber hp K _)).trans
    (deg'.trans (h₀ P'.base P'.fiber hp' K _)).symm
  obtain ⟨le, re⟩ := qrrFibreCutRange c c' hl hr (hg P _) (hg P' _) L he
    (qrrFiberWeightPositive A k d N i D.base D.fiber hd K s)
  rw [markedMapCurveMap_id, Category.comp_id] at el er
  exact ⟨el.symm.trans (le.trans el'), er.symm.trans (re.trans er')⟩

theorem qrrGluedAvoid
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
    (∀ p, p ∉ Set.range ((fam(a,A,n₁,d₁).obj z).fiber.of.obj.curve.marking i₁) →
      ((G.glue z).left ≫ markedMapCurveMap f.hom) p ∉ Set.range (G.glue w).right) ∧
    (∀ p, p ∉ Set.range ((fam(b,A,n₂,d₂).obj z).fiber.of.obj.curve.marking i₂) →
      ((G.glue z).right ≫ markedMapCurveMap f.hom) p ∉ Set.range (G.glue w).left) := by
  let z := inc(U,T).obj x
  let w := inc(U,T).obj y
  have prop {n : ℕ} {β : H₂(A)} (p : StackOver.Hom U M(A,n,β))
      (q : U.X.toSchPseudofunctor.CoGrothendieck) :
      (degreeStableMapProperty A n β).prop ⟨op (fam(p,A,n,β).obj q).base⟩
        (fam(p,A,n,β).obj q).fiber := by
    have := degreeStableMapProperty_isClosed A n β
    exact ((p.left.app ⟨op q.base⟩).toFunctor.obj q.fiber).1.fiber.property
  have h := qrrFibreComparison A (G.glue z) (G.glue w) f.hom hl hr d₁ d
    (prop a z) (prop a w) (prop ι z)
  let π := (fam(ι,A,k,d).obj z).fiber.of.obj.curve.toBase
  have le := qrrGeometricCover π _ _ (fun K _ _ s => (h K s).1)
  have re := qrrGeometricCover π _ _ (fun K _ _ s => (h K s).2)
  obtain ⟨al, ar⟩ := qrrAvoidanceOfRange (G.glue z)
  exact ⟨fun p hp hmem => al p hp ((Set.ext_iff.mp re _).mpr hmem),
    fun p hp hmem => ar p hp ((Set.ext_iff.mp le _).mpr hmem)⟩

theorem qrrGluedRestriction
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
    (∃ l, l ≫ (G.glue w).left = (G.glue z).left ≫ markedMapCurveMap f.hom) ∧
    (∃ r, r ≫ (G.glue w).right = (G.glue z).right ≫ markedMapCurveMap f.hom) := by
  let z := inc(U,T).obj x
  let w := inc(U,T).obj y
  obtain ⟨al, ar⟩ := qrrGluedAvoid A i₁ i₂ e hl hr d₁ d₂ d hd U a b cart ι G T x y f hf
  obtain ⟨⟨s, t⟩, l, r⟩ := (G.glue w).closed
  constructor
  · obtain ⟨W, hw, hp⟩ := qrrMarkingDense (fam(a,A,n₁,d₁).obj z).fiber.of.obj.curve i₁
    exact qrrGluedFactor (G.glue w).isPushout _ W hw (fun p h => al p (hp p h))
  · obtain ⟨W, hw, hp⟩ := qrrMarkingDense (fam(b,A,n₂,d₂).obj z).fiber.of.obj.curve i₂
    exact qrrGluedFactor (G.glue w).isPushout.flip _ W hw (fun p h => ar p (hp p h))

theorem qrrGluedIso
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
    ∃ (l : (fam(a,A,n₁,d₁).obj z).fiber.of.obj.curve.total ≅
           (fam(a,A,n₁,d₁).obj w).fiber.of.obj.curve.total)
      (r : (fam(b,A,n₂,d₂).obj z).fiber.of.obj.curve.total ≅
           (fam(b,A,n₂,d₂).obj w).fiber.of.obj.curve.total),
      l.hom ≫ (G.glue w).left = (G.glue z).left ≫ markedMapCurveMap f.hom ∧
      r.hom ≫ (G.glue w).right = (G.glue z).right ≫ markedMapCurveMap f.hom := by
  let z := inc(U,T).obj x
  let w := inc(U,T).obj y
  have hfi : ∃ h, f.inv.base.left = eqToHom h := by
    obtain ⟨j, hj⟩ := hf
    refine ⟨j.symm, ?_⟩
    have h' : f.inv.base.left ≫ f.hom.base.left = 𝟙 _ := congrArg (fun t => t.base.left) f.inv_hom_id
    rw [hj] at h'
    apply (cancel_mono (eqToHom j)).mp
    rw [h', eqToHom_trans, eqToHom_refl]
  let c : (fam(ι,A,k,d).obj z).fiber.of.obj.curve.total ≅
          (fam(ι,A,k,d).obj w).fiber.of.obj.curve.total :=
    ⟨markedMapCurveMap f.hom, markedMapCurveMap f.inv,
      by rw [← markedMapCurveMap_comp, f.hom_inv_id, markedMapCurveMap_id],
      by rw [← markedMapCurveMap_comp, f.inv_hom_id, markedMapCurveMap_id]⟩
  obtain ⟨l, r⟩ := qrrGluedRestriction A i₁ i₂ e hl hr d₁ d₂ d hd U a b cart ι G T x y f hf
  obtain ⟨l', r'⟩ := qrrGluedRestriction A i₁ i₂ e hl hr d₁ d₂ d hd U a b cart ι G T y x f.symm hfi
  obtain ⟨_, lz, rz⟩ := (G.glue z).closed
  obtain ⟨_, lw, rw'⟩ := (G.glue w).closed
  obtain ⟨L, hL⟩ := qrrBranchIso (G.glue z).left (G.glue w).left c l l'
  obtain ⟨R, hR⟩ := qrrBranchIso (G.glue z).right (G.glue w).right c r r'
  exact ⟨L, R, hL, hR⟩


end HodgeAtoms
