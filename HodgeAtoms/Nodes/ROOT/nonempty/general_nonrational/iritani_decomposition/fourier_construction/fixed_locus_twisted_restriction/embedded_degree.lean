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

/-- The numerical class of a reduced embedded source depends only on its range
and the restriction of the ambient map, independently of the markings. -/
theorem bigJFixed_embedded_degree (V : SmoothProjectiveComplexVariety)
    {C Y : Scheme.{0}} (i : V.scheme ⟶ Y) [Mono i] (f : C ⟶ Y)
    {m n : ℕ} (A : MarkedMapObject V.over.hom (𝟙 S) m)
    (B : MarkedMapObject V.over.hom (𝟙 S) n)
    {d e : effectiveNumericalCurveClasses V.over.hom}
    (hA : A.of.obj.IsStableMap) (hB : B.of.obj.IsStableMap)
    (hd : ∃ β ∈ representedStableMapHomologyClasses V.over d,
      markedMapDescendedDegreeOpen V.structureMap m (Over.mk (𝟙 S)) A β = ⊤)
    (he : ∃ β ∈ representedStableMapHomologyClasses V.over e,
      markedMapDescendedDegreeOpen V.structureMap n (Over.mk (𝟙 S)) B β = ⊤)
    (a : A.of.obj.curve.total ⟶ C) (b : B.of.obj.curve.total ⟶ C)
    [IsClosedImmersion a] [IsClosedImmersion b] (hr : Set.range a = Set.range b)
    (ha : a ≫ f = A.of.obj.map ≫ pullback.fst _ _ ≫ i)
    (hb : b ≫ f = B.of.obj.map ≫ pullback.fst _ _ ≫ i) : d = e := by
  have : IsReduced A.of.obj.curve.total := isReduced_of_prestableFamily_field ℂ A.of.obj.curve.toBase
  have : IsReduced B.of.obj.curve.total := isReduced_of_prestableFamily_field ℂ B.of.obj.curve.toBase
  have hk : a.ker = b.ker := le_antisymm
    (Stacks.AlgebraicGeometry.IsClosedImmersion.ker_le_ker_of_range_subset a b hr.ge)
    (Stacks.AlgebraicGeometry.IsClosedImmersion.ker_le_ker_of_range_subset b a hr.le)
  let p := IsClosedImmersion.lift a b hk.le
  have : IsIso p := IsClosedImmersion.isIso_lift a b hk
  let g := A.of.obj.map ≫ pullback.fst V.over.hom (𝟙 S)
  have hp : p ≫ g = B.of.obj.map ≫ pullback.fst _ _ := by
    apply (cancel_mono i).mp
    dsimp only [g]
    rw [Category.assoc, Category.assoc, Category.assoc, ← ha, ← hb,
      ← Category.assoc, IsClosedImmersion.lift_fac]
  have : IsNoetherian A.of.obj.curve.total := isNoetherian_markedMap_curve_total _ _ _ A
  have : IsNoetherian B.of.obj.curve.total := isNoetherian_markedMap_curve_total _ _ _ B
  have hcy : markedMapPointImageCycle V.over.hom A = markedMapPointImageCycle V.over.hom B := by
    have H := imageCycle_closedCover g (fun _ : Unit => B.of.obj.curve.total) (fun _ => p)
      (fun x => ⟨(), p.surjective x⟩) (fun _ _ _ _ _ _ => Subsingleton.elim _ _)
    rw [Fintype.sum_unique] at H
    exact H.trans (congrArg (@imageCycle B.of.obj.curve.total V.scheme _) hp)
  let P := Over.mk (𝟙 S)
  let : LocallyOfFiniteType P.hom := inferInstanceAs (LocallyOfFiniteType (𝟙 S))
  let : IsGrothendieckProjective V.structureMap :=
    smoothProjectiveComplexVariety_isGrothendieckProjective V
  have deg {k : ℕ} (G : MarkedMapObject V.over.hom (𝟙 S) k)
      (hs : G.of.obj.IsStableMap) (c : effectiveNumericalCurveClasses V.over.hom)
      (hc : ∃ β ∈ representedStableMapHomologyClasses V.over c,
        markedMapDescendedDegreeOpen V.structureMap k P G β = ⊤) :
      QuotientAddGroup.mk (markedMapPointImageCycle V.over.hom G) = c.val := by
    obtain ⟨β,hβ,ht⟩ := hc
    have h : (degreeStableMapProperty V k β).prop ⟨op P⟩ G :=
      degreeStableMapProperty_intro ht (stableMapObjectProperty_prop_iff.mpr hs)
    let F : GenusZeroStableMap V.over k β P :=
      ⟨⟨G, degreeStableMapProperty_stable h⟩,
      markedMapDegreeLocus_eq_univ_of_prop V.scheme V.structureMap k P G β
        (degreeStableMapProperty_degree h)⟩
    exact quotient_mk_markedMapPointImageCycle_eq V c F hβ
  apply Subtype.ext
  rw [← deg A hA d hd, ← deg B hB e he, hcy]

end HodgeAtoms
