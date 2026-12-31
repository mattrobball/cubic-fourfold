module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.descended_degree_open_top
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.degree_one_line_incidence_stack_components_forward_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.curve_cycle_decomposition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes.at_arity.api
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness
import StacksFrontier.AlgebraicGeometry.Morphisms.Misc.ClosedImmersionReducedLift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape_cycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.stabilization_pullback_aux
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stable_map_point
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.glue_total_aut»
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.degree_zero_unstable_no_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_basic_geometry_nonconstant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
import HodgeAtoms.Nodes.def.concept.gw.marked_map_fibre_degree_eq_of_iso
import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
import StacksFrontier.AlgebraicGeometry.Properties.DimensionFunctionClosure
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor.api
public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms


set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ
open CategoryTheory.Limits IsLocalRing Opposite
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped Bicategory

/-- A fixed shape has a stable centre, and its total numerical class is the
sum of the pushed-forward central class and the classes of its branches. -/
theorem bigJFixed_shape_degree (Y F : SmoothProjectiveComplexVariety)
    (i : F.over ⟶ Y.over) {m s : ℕ} (G : MarkedMapObject Y.over.hom (𝟙 S) (m+1))
    (e : effectiveNumericalCurveClasses F.over.hom)
    (σ : Fin m → Fin s) (d : Fin s → effectiveNumericalCurveClasses Y.over.hom)
    (h : IsBigJFixedShape Y F i G ⟨s,e,σ,d⟩)
    [IsClosedImmersion i.left] (hG : G.of.obj.IsStableMap)
    (d₀ : effectiveNumericalCurveClasses Y.over.hom)
    (hd₀ : ∃ β ∈ representedStableMapHomologyClasses Y.over d₀,
      markedMapDescendedDegreeOpen Y.structureMap (m+1) (Over.mk (𝟙 S)) G β = ⊤) :
    (e ≠ 0 ∨ 3 ≤ s+1) ∧
      (show effectiveNumericalCurveClasses Y.over.hom from numericalInclusionPushforward i.left (Over.w i) e) + ∑ l, d l = d₀ := by
  obtain ⟨A,a,hA,he,ha,_,hmap,_,_,Z,hdis,hcov,hZ⟩ := (IsBigJFixedShape_iff Y F i G _).mp h
  let P := Over.mk (𝟙 S)
  let : LocallyOfFiniteType P.hom := inferInstanceAs (LocallyOfFiniteType (𝟙 S))
  let : QuasiCompact P.hom := inferInstanceAs (QuasiCompact (𝟙 S))
  have deg (V : SmoothProjectiveComplexVariety) {k : ℕ} (G : MarkedMapObject V.over.hom (𝟙 S) k)
      (hs : G.of.obj.IsStableMap) (c : effectiveNumericalCurveClasses V.over.hom)
      (hc : ∃ β ∈ representedStableMapHomologyClasses V.over c,
        markedMapDescendedDegreeOpen V.structureMap k P G β = ⊤) :
      QuotientAddGroup.mk (markedMapPointImageCycle V.over.hom G) = c.val := by
    let : IsGrothendieckProjective V.structureMap :=
      smoothProjectiveComplexVariety_isGrothendieckProjective V
    obtain ⟨β,hβ,ht⟩ := hc
    have hp : (degreeStableMapProperty V k β).prop ⟨op P⟩ G :=
      degreeStableMapProperty_intro ht (stableMapObjectProperty_prop_iff.mpr hs)
    let M : GenusZeroStableMap V.over k β P :=
      ⟨⟨G, degreeStableMapProperty_stable hp⟩,
      markedMapDegreeLocus_eq_univ_of_prop V.scheme V.structureMap k P G β
        (degreeStableMapProperty_degree hp)⟩
    exact quotient_mk_markedMapPointImageCycle_eq V c M hβ
  have hcen := deg F A hA e he
  constructor
  · apply or_iff_not_imp_left.mpr
    intro hn
    have hzero : e = 0 := not_not.mp hn
    obtain ⟨L,hL⟩ := exists_isAmple_of_smoothProjectiveComplexVariety F
    let K : AddSubgroup (oneCycleGroup F.scheme) :=
      ⨅ M : InvertibleSheaf F.scheme, (oneCyclePairing F.structureMap M).ker
    have hmem : markedMapPointImageCycle F.over.hom A ∈ K :=
      (QuotientAddGroup.eq_zero_iff (N := K) _).mp (hcen.trans (by rw [hzero]; rfl))
    have hz := markedMapFibreDegree_eq_zero_of_oneCyclePairing_markedMapPointImageCycle_eq_zero
      F (s+1) L hL A (AddMonoidHom.mem_ker.mp (AddSubgroup.mem_iInf.mp hmem L))
    by_contra! hlt
    apply (degreeZero_unstable_no_complex_family F (s+1) hlt).false
    refine ⟨A,degreeStableMapProperty_intro ?_ (stableMapObjectProperty_prop_iff.mpr hA)⟩
    apply descendedDegreeOpen_top_of_fibreDegree F.structureMap (s+1) P A 0
    intro t
    have et : t = 𝟙 P := Over.OverMorphism.ext (by
      have ht := Over.w t
      change t.left ≫ 𝟙 S = 𝟙 S at ht
      exact (Category.comp_id t.left).symm.trans ht)
    subst t
    exact (markedMapFibreDegree_eq_of_iso F.scheme F.structureMap (s+1)
      ((Cat.Hom.toNatIso ((markedMapSlicePseudofunctor F.structureMap (s+1)).mapId
        (LocallyDiscrete.mk (op P)))).app A)).trans hz
  let C := G.of.obj.curve
  let f := G.of.obj.map ≫ pullback.fst Y.over.hom (𝟙 S)
  let g := A.of.obj.map ≫ pullback.fst F.over.hom (𝟙 S)
  have : IsNoetherian C.total := isNoetherian_markedMap_curve_total _ _ _ G
  have : IsNoetherian A.of.obj.curve.total := isNoetherian_markedMap_curve_total _ _ _ A
  let q := QuotientAddGroup.mk' (⨅ L : InvertibleSheaf Y.scheme, (oneCyclePairing Y.structureMap L).ker)
  have hc : q (imageCycle (a ≫ f)) = (numericalInclusionPushforward i.left (Over.w i) e).val := by
    change a ≫ f = g ≫ i.left at hmap
    rw [hmap]
    change _ = properNumericalCurvePushforward i.left (Over.w i) e.val
    rw [← hcen, properNumericalCurvePushforward_mk]
    apply congrArg q
    apply Subtype.ext
    let : A.of.obj.curve.total.Over S := ⟨A.of.obj.curve.toBase⟩
    let : F.over.left.Over S := ⟨F.structureMap⟩
    let : Y.over.left.Over S := ⟨Y.structureMap⟩
    let : PrestableFamily A.of.obj.curve.toBase := A.of.obj.curve.prestableFamily
    have : LocallyOfFiniteType (A.of.obj.curve.total ↘ S) :=
      inferInstanceAs (LocallyOfFiniteType A.of.obj.curve.toBase)
    have : LocallyOfFiniteType (F.over.left ↘ S) := inferInstanceAs (LocallyOfFiniteType F.structureMap)
    have : LocallyOfFiniteType (Y.over.left ↘ S) := inferInstanceAs (LocallyOfFiniteType Y.structureMap)
    have : Scheme.Hom.IsOver g S := ⟨by
      change (A.of.obj.map ≫ pullback.fst _ _) ≫ F.over.hom = A.of.obj.curve.toBase
      rw [Category.assoc, pullback.condition, Category.comp_id, A.of.obj.w]⟩
    have : Scheme.Hom.IsOver i.left S := ⟨Over.w i⟩
    exact (AlgebraicCycle.map_height_comp ℂ g i.left (fundamentalCycle A.of.obj.curve.total))
  let occ := fun u => (Z u).Nonempty
  have free (u) (hu : ¬ occ u) : d u = 0 := by
    have hz := hZ u
    dsimp only at hz
    split_ifs at hz with ht
    · exact ht.2
    obtain ⟨B,b,_,_,_,_,_,hr,_⟩ := hz
    exact (hu ⟨b (B.of.obj.curve.marking (Fin.last _) (closedPoint ℂ)), hr ▸ ⟨_,rfl⟩⟩).elim
  have branch (u : Subtype occ) :
      ∃ (D : Scheme.{0}) (b : D ⟶ C.total) (_hn : IsNoetherian D),
        IsClosedImmersion b ∧ Set.range b = Z u ∧
        (Z u ∩ Set.range a).Subsingleton ∧
        q (imageCycle (b ≫ f)) = (d u).val := by
    have hz := hZ u
    dsimp only at hz
    split_ifs at hz
    · exact (u.property.ne_empty hz.1).elim
    obtain ⟨B,b,hs,hb,hbc,_,hm,hr,hi,_⟩ := hz
    refine ⟨_, b, isNoetherian_markedMap_curve_total _ _ _ B,hbc,hr,?_,?_⟩
    · rw [hi]
      rintro _ ⟨t,rfl⟩ _ ⟨t',rfl⟩
      rw [Subsingleton.elim t t']
    · change b ≫ f = _ at hm
      rw [hm]
      exact deg Y B hs (d u) hb
  choose D b hD hb using branch
  let E : Option (Subtype occ) → Scheme.{0} := fun
    | none => A.of.obj.curve.total
    | some u => D u
  let p : ∀ u, E u ⟶ C.total
    | none => a
    | some u => b u
  have : ∀ u, IsNoetherian (E u) := by
    rintro (_|u)
    · exact isNoetherian_markedMap_curve_total _ _ _ A
    · exact hD u
  have : ∀ u, IsClosedImmersion (p u) := by
    rintro (_|u)
    · exact ha
    · exact (hb u).1
  have cov (x : C.total) : ∃ u, x ∈ Set.range (p u) := by
    have hx : x ∈ Set.range a ∪ (⋃ u, Z u) := hcov.symm ▸ Set.mem_univ _
    rcases hx with hx | hx
    · exact ⟨none,hx⟩
    obtain ⟨u,hu⟩ := Set.mem_iUnion.mp hx
    let v : Subtype occ := ⟨u,x,hu⟩
    exact ⟨some v, (hb v).2.1.symm ▸ hu⟩
  have sep (x : C.total) (hx : Order.height x = 1) (u v)
      (hu : x ∈ Set.range (p u)) (hv : x ∈ Set.range (p v)) : u = v := by
    have aux (w : Subtype occ) (hw : x ∈ Set.range (b w)) (ha' : x ∈ Set.range a) : False := by
      have : IsClosedImmersion (b w) := (hb w).1
      have : IsClosed (Z w) := (hb w).2.1 ▸ (b w).isClosedEmbedding.isClosed_range
      have hmem : x ∈ Z w ∩ Set.range a := ⟨(hb w).2.1 ▸ hw,ha'⟩
      have eq := (hb w).2.2.1.eq_singleton_of_mem hmem
      have hh := Order.height_eq_zero.mpr ((Stacks.AlgebraicGeometry.isMin_iff_isClosed_singleton x).mpr
        (eq ▸ this.inter a.isClosedEmbedding.isClosed_range))
      exact zero_ne_one (hh.symm.trans hx)
    match u, v with
    | none, none => rfl
    | some w, none => exact (aux w hu hv).elim
    | none, some w => exact (aux w hv hu).elim
    | some w, some z =>
      apply congrArg some
      apply Subtype.ext
      by_contra hne
      have hw : x ∈ Z w := by rw [← (hb w).2.1]; exact hu
      have hz : x ∈ Z z := by rw [← (hb z).2.1]; exact hv
      exact Set.disjoint_left.mp (hdis w z hne) hw hz
  have H := congrArg q (imageCycle_closedCover f E p cov sep)
  rw [map_sum, Fintype.sum_option] at H
  have hd : ∑ u : Subtype occ, d u = ∑ u, d u := by
    rw [← Fintype.sum_subtype_add_sum_subtype occ d]
    rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun u : {u // ¬ occ u} => d u)
      (fun u _ => free u u.property), add_zero]
  apply Subtype.ext
  rw [← hd, AddSubmonoid.coe_add, AddSubmonoid.coe_finsetSum, ← deg Y G hG d₀ hd₀]
  exact (congrArg₂ (· + ·) hc (Finset.sum_congr rfl fun u _ => (hb u).2.2.2)).symm.trans H.symm

end HodgeAtoms
