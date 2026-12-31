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
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_normalization
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_special_points
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_component_degree
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_nested
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_positive
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_components
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_puncture
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_puncture_image
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_branch_components
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_separation
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_labels
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_singular
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_smooth_off
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_marks_off
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_weight_sum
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
theorem qrrWeightTransport {K : Type} [Field K] [IsAlgClosed K] {n m : ℕ}
    (C : PointedPrestableFamily (Spec (.of K)) n)
    (D : PointedPrestableFamily (Spec (.of K)) m)
    (i : C.total ⟶ D.total) [IsClosedImmersion i] (hi : i ≫ D.toBase = C.toBase)
    (h : ∀ z, (z ∉ C.toBase.smoothLocus ∨ ∃ j, z ∈ Set.range (C.marking j)) ↔
      (i z ∉ D.toBase.smoothLocus ∨ ∃ j, i z ∈ Set.range (D.marking j)))
    (hC : Stack.GenusZero C.toBase) (L : InvertibleSheaf D.total)
    [Fintype (irreducibleComponents C.total)] :
    letI : C.total.Over (Spec (.of K)) := ⟨C.toBase⟩
    (∑ v : irreducibleComponents C.total,
      let x := i v.property.1.genericPoint
      let g := D.total.fromSpecResidueField x
      letI : g.normalization.Over (Spec (.of K)) := ⟨g.fromNormalization ≫ D.toBase⟩
      (-2 : ℤ) + HodgeAtoms.specialPointCount D x +
        3 * ((InvertibleSheaf.pullback g.fromNormalization).obj L).eulerDegree K) =
      3 * ((InvertibleSheaf.pullback i).obj L).eulerDegree K + n - 2 := by
  refine Eq.trans ?_ (qrrWeightSum C hC ((InvertibleSheaf.pullback i).obj L))
  apply Finset.sum_congr rfl
  intro v _
  let x := v.property.1.genericPoint
  obtain ⟨e, he⟩ := qrrComponentNormalization i x
  have h₁ := qrrSpecialPointWeight C D i x e he h
  have h₂ := qrrComponentDegreeTransport C.toBase D.toBase i hi x
    ⟨v.val, v.property, v.property.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ v.property)⟩ e he L
  exact congrArg₂ (· + ·) (congrArg (fun t : ℕ => (-2 : ℤ) + t) h₁.symm)
    (congrArg (fun t : ℤ => 3 * t) h₂.symm)



theorem qrrWeightedCuts {X : Type} [TopologicalSpace X] (L R A B : Set X)
    (x y p q : X) (lc : IsClosed L) (rc : IsClosed R) (ac : IsClosed A) (bc : IsClosed B)
    (lr : L ∪ R = Set.univ) (ab : A ∪ B = Set.univ)
    (ix : L ∩ R = {x}) (iy : A ∩ B = {y})
    (lp : p ∈ L \ R) (ap : p ∈ A \ B) (rq : q ∈ R \ L) (bq : q ∈ B \ A)
    (cl : IsPreconnected (L \ R)) (cr : IsPreconnected (R \ L))
    (ca : IsPreconnected (A \ B)) (cb : IsPreconnected (B \ A))
    (dl : closure (L \ R) = L) (dr : closure (R \ L) = R)
    (da : closure (A \ B) = A) (db : closure (B \ A) = B)
    {I J : Type} [Fintype I] [Fintype J] (C : I → Set X) (D : J → Set X)
    (hC : Function.Injective C) (hD : Function.Injective D)
    (hc : ∀ i, C i ∈ irreducibleComponents X) (hd : ∀ j, D j ∈ irreducibleComponents X)
    (hL : L = ⋃ i, C i) (hA : A = ⋃ j, D j)
    (w : Set X → ℤ) (posC : ∀ i, 0 < w (C i)) (posD : ∀ j, 0 < w (D j))
    (hw : ∑ i, w (C i) = ∑ j, w (D j)) : L = A ∧ R = B := by
  have eq : L = A := by
    rcases qrrSeparatingCuts L R A B x y p q lc rc ac bc lr ab ix iy lp ap rq bq cl cr ca cb
      dl dr da db with ⟨h, _⟩ | ⟨h, _⟩
    · rw [hL, hA] at h ⊢
      exact qrrCutWeightStrict C D hC hD (qrrWeightInclusion C D hc hd h) w posD hw
    · rw [hL, hA] at h ⊢
      exact (qrrCutWeightStrict D C hD hC (qrrWeightInclusion D C hd hc h) w posC hw.symm).symm
  refine ⟨eq, ?_⟩
  have k : R \ L = B \ A := by
    rw [← eq] at ab ⊢
    ext t
    have h₁ : t ∈ L ∪ R := lr.symm ▸ Set.mem_univ t
    have h₂ : t ∈ L ∪ B := ab.symm ▸ Set.mem_univ t
    simp only [Set.mem_union] at h₁ h₂
    exact ⟨fun a => ⟨h₂.resolve_left a.2, a.2⟩, fun a => ⟨h₁.resolve_left a.2, a.2⟩⟩
  exact dr.symm.trans ((congrArg closure k).trans db)

theorem qrrBranchPuncture {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    (C : PointedPrestableFamily (Spec (.of K)) n) (j : Fin n) {D : Scheme.{0}}
    (i : C.total ⟶ D) [IsClosedImmersion i] (R : Set D) (hp : i ⁻¹' R = Set.range (C.marking j)) :
    IsPreconnected (Set.range i \ R) ∧ closure (Set.range i \ R) = Set.range i := by
  obtain ⟨hc, hd⟩ := qrrPuncturedConnected C j
  exact qrrPunctureImage i i.isClosedEmbedding R _ hp hc hd

theorem qrrWeightedBranchRange {K : Type} [Field K] [IsAlgClosed K] {n m : ℕ}
    (C C' : PointedPrestableFamily (Spec (.of K)) n)
    (D : PointedPrestableFamily (Spec (.of K)) m)
    (i : C.total ⟶ D.total) (j : C'.total ⟶ D.total)
    [IsClosedImmersion i] [IsClosedImmersion j]
    (hi : i ≫ D.toBase = C.toBase) (hj : j ≫ D.toBase = C'.toBase)
    (si : ∀ z, (z ∉ C.toBase.smoothLocus ∨ ∃ a, z ∈ Set.range (C.marking a)) ↔
      (i z ∉ D.toBase.smoothLocus ∨ ∃ a, i z ∈ Set.range (D.marking a)))
    (sj : ∀ z, (z ∉ C'.toBase.smoothLocus ∨ ∃ a, z ∈ Set.range (C'.marking a)) ↔
      (j z ∉ D.toBase.smoothLocus ∨ ∃ a, j z ∈ Set.range (D.marking a)))
    (gc : Stack.GenusZero C.toBase) (gc' : Stack.GenusZero C'.toBase)
    (L : InvertibleSheaf D.total)
    [Fintype (irreducibleComponents C.total)] [Fintype (irreducibleComponents C'.total)]
    (deg : letI : C.total.Over (Spec (.of K)) := ⟨C.toBase⟩
           letI : C'.total.Over (Spec (.of K)) := ⟨C'.toBase⟩
           ((InvertibleSheaf.pullback i).obj L).eulerDegree K =
           ((InvertibleSheaf.pullback j).obj L).eulerDegree K)
    (R B : Set D.total) (x y p q : D.total) (rc : IsClosed R) (bc : IsClosed B)
    (lr : Set.range i ∪ R = Set.univ) (ab : Set.range j ∪ B = Set.univ)
    (ix : Set.range i ∩ R = {x}) (iy : Set.range j ∩ B = {y})
    (lp : p ∈ Set.range i \ R) (ap : p ∈ Set.range j \ B)
    (rq : q ∈ R \ Set.range i) (bq : q ∈ B \ Set.range j)
    (cl : IsPreconnected (Set.range i \ R)) (cr : IsPreconnected (R \ Set.range i))
    (ca : IsPreconnected (Set.range j \ B)) (cb : IsPreconnected (B \ Set.range j))
    (dl : closure (Set.range i \ R) = Set.range i) (dr : closure (R \ Set.range i) = R)
    (da : closure (Set.range j \ B) = Set.range j) (db : closure (B \ Set.range j) = B)
    (pos : ∀ v : irreducibleComponents D.total,
      let z := v.property.1.genericPoint
      let g := D.total.fromSpecResidueField z
      letI : g.normalization.Over (Spec (.of K)) := ⟨g.fromNormalization ≫ D.toBase⟩
      0 < (-2 : ℤ) + HodgeAtoms.specialPointCount D z +
        3 * ((InvertibleSheaf.pullback g.fromNormalization).obj L).eulerDegree K) :
    Set.range i = Set.range j ∧ R = B := by
  let wt (z : D.total) :=
    let g := D.total.fromSpecResidueField z
    letI : g.normalization.Over (Spec (.of K)) := ⟨g.fromNormalization ≫ D.toBase⟩
    (-2 : ℤ) + HodgeAtoms.specialPointCount D z +
      3 * ((InvertibleSheaf.pullback g.fromNormalization).obj L).eulerDegree K
  let w (v : Set D.total) := if h : v ∈ irreducibleComponents D.total then wt h.1.genericPoint else 0
  have hw (v : Set D.total) (h : v ∈ irreducibleComponents D.total) :
      w v = wt h.1.genericPoint := dif_pos h
  obtain ⟨inj, cov, comp⟩ := qrrBranchComponents i i.isClosedEmbedding R rc lr dl
  obtain ⟨inj', cov', comp'⟩ := qrrBranchComponents j j.isClosedEmbedding B bc ab da
  refine qrrWeightedCuts _ _ _ _ x y p q i.isClosedEmbedding.isClosed_range rc
    j.isClosedEmbedding.isClosed_range bc lr ab ix iy lp ap rq bq cl cr ca cb dl dr da db
    _ _ inj inj' (fun v => (comp v).choose) (fun v => (comp' v).choose) cov cov' w ?_ ?_ ?_
  · intro v
    rw [hw _ (comp v).choose]
    exact pos ⟨_, (comp v).choose⟩
  · intro v
    rw [hw _ (comp' v).choose]
    exact pos ⟨_, (comp' v).choose⟩
  · have hi' := qrrWeightTransport C D i hi si gc L
    have hj' := qrrWeightTransport C' D j hj sj gc' L
    dsimp only at hi' hj' deg
    rw [deg] at hi'
    refine Eq.trans ?_ ((hi'.trans hj'.symm).trans ?_)
    · apply Finset.sum_congr rfl
      intro v _
      exact (hw _ (comp v).choose).trans (congrArg wt (comp v).choose_spec)
    · apply Finset.sum_congr rfl
      intro v _
      exact ((hw _ (comp' v).choose).trans (congrArg wt (comp' v).choose_spec)).symm


theorem qrrGluingSpecial
    {K : Type} [Field K] [IsAlgClosed K] {n m k : ℕ}
    {P : PointedPrestableFamily (Spec (.of K)) n}
    {Q : PointedPrestableFamily (Spec (.of K)) m}
    {D : PointedPrestableFamily (Spec (.of K)) k}
    {a : Fin n} {b : Fin m} {e : OneNodeMarks a b ≃ Fin k}
    {l : P.total ⟶ D.total} {r : Q.total ⟶ D.total}
    (c : QrrFibreCut P Q D a b e l r)
    (hl : l ⁻¹' Set.range r = Set.range (P.marking a)) (x : P.total) :
    (x ∉ P.toBase.smoothLocus ∨ ∃ j, x ∈ Set.range (P.marking j)) ↔
    (l x ∉ D.toBase.smoothLocus ∨ ∃ j, l x ∈ Set.range (D.marking j)) := by
  by_cases h : x ∈ Set.range (P.marking a)
  · obtain ⟨s, rfl⟩ := h
    exact iff_of_true (.inr ⟨a, s, rfl⟩) (.inl (qrrNodeNotSmooth c s))
  · exact or_congr (not_congr (qrrSmoothOffNode c x h)) (qrrGluingMarkMembership c hl x h)

theorem qrrFibreCutRange
    {K : Type} [Field K] [IsAlgClosed K] {n m k : ℕ}
    {P : PointedPrestableFamily (Spec (.of K)) n}
    {Q : PointedPrestableFamily (Spec (.of K)) m}
    {D : PointedPrestableFamily (Spec (.of K)) k}
    {a : Fin n} {b : Fin m} {e : OneNodeMarks a b ≃ Fin k}
    {l : P.total ⟶ D.total} {r : Q.total ⟶ D.total}
    (c : QrrFibreCut P Q D a b e l r)
    {P' : PointedPrestableFamily (Spec (.of K)) n}
    {Q' : PointedPrestableFamily (Spec (.of K)) m}
    {l' : P'.total ⟶ D.total} {r' : Q'.total ⟶ D.total}
    (c' : QrrFibreCut P' Q' D a b e l' r')
    (hl : 2 ≤ n) (hr : 2 ≤ m) (gp : Stack.GenusZero P.toBase) (gp' : Stack.GenusZero P'.toBase)
    (L : InvertibleSheaf D.total)
    (deg : letI : P.total.Over (Spec (.of K)) := ⟨P.toBase⟩
           letI : P'.total.Over (Spec (.of K)) := ⟨P'.toBase⟩
           ((InvertibleSheaf.pullback l).obj L).eulerDegree K =
           ((InvertibleSheaf.pullback l').obj L).eulerDegree K)
    (pos : ∀ v : irreducibleComponents D.total,
      let z := v.property.1.genericPoint
      let g := D.total.fromSpecResidueField z
      letI : g.normalization.Over (Spec (.of K)) := ⟨g.fromNormalization ≫ D.toBase⟩
      0 < (-2 : ℤ) + HodgeAtoms.specialPointCount D z +
        3 * ((InvertibleSheaf.pullback g.fromNormalization).obj L).eulerDegree K) :
    Set.range l = Set.range l' ∧ Set.range r = Set.range r' := by
  have ft {i : ℕ} (C : PointedPrestableFamily (Spec (.of K)) i) :
      Nonempty (Fintype (irreducibleComponents C.total)) := by
    letI : IsLocallyNoetherian C.total := LocallyOfFiniteType.isLocallyNoetherian C.toBase
    letI : CompactSpace C.total := QuasiCompact.compactSpace_of_compactSpace C.toBase
    letI : IsNoetherian C.total := ⟨⟩
    letI : Finite (irreducibleComponents C.total) := finite_irreducibleComponents_of_isNoetherian
    exact ⟨Fintype.ofFinite _⟩
  letI := (ft P).some
  letI := (ft P').some
  obtain ⟨il, ir, _, cov⟩ := Stack.pushoutBasic_A4 (S := Spec (.of K)) c.po
  obtain ⟨il', ir', _, cov'⟩ := Stack.pushoutBasic_A4 (S := Spec (.of K)) c'.po
  obtain ⟨al, ar, x, ix⟩ := qrrFibreSeparation c
  obtain ⟨al', ar', y, iy⟩ := qrrFibreSeparation c'
  obtain ⟨cl, dl⟩ := qrrBranchPuncture P a l _ al
  obtain ⟨cr, dr⟩ := qrrBranchPuncture Q b r _ ar
  obtain ⟨ca, da⟩ := qrrBranchPuncture P' a l' _ al'
  obtain ⟨cb, db⟩ := qrrBranchPuncture Q' b r' _ ar'
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hl
  haveI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hr
  obtain ⟨t, ht⟩ := exists_ne a
  obtain ⟨v, hv⟩ := exists_ne b
  obtain ⟨lp, rq⟩ := qrrFibreCutLabel c al ar ⟨t,ht⟩ ⟨v,hv⟩ (IsLocalRing.closedPoint K)
  obtain ⟨ap, bq⟩ := qrrFibreCutLabel c' al' ar' ⟨t,ht⟩ ⟨v,hv⟩ (IsLocalRing.closedPoint K)
  exact qrrWeightedBranchRange P P' D l l' c.left c'.left (qrrGluingSpecial c al)
    (qrrGluingSpecial c' al') gp gp' L deg _ _ x y _ _ r.isClosedEmbedding.isClosed_range
    r'.isClosedEmbedding.isClosed_range (Set.eq_univ_of_forall cov) (Set.eq_univ_of_forall cov')
    ix iy lp ap rq bq cl cr ca cb dl dr da db pos


end HodgeAtoms
