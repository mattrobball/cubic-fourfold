module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_component_sums
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite.fiber_class_eq_stable_class.relative_line_prestable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite.fiber_class_eq_stable_class.relative_line_genus_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite.fiber_class_eq_stable_class.fiber_homology_equality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class_eq_marked_map_fibre_degree
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.marked_map_degree_locus.api.mem_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.line_pointed_family
import TauCeti.AlgebraicGeometry.Curves.StableMaps.ProjectiveLine
import TauCeti.RingTheory.Nagata

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "U₀" => Over.mk (𝟙 S)

/-- A nonconstant projective-line map represents its integral homology
degree on the unmarked stable-map stack. -/
theorem seidelStableUnmarkedLine (Y : Over S) (u : Pline ⟶ Y)
    (h : ¬ (Set.range u.left).Subsingleton) :
    letI : LocallyOfFiniteType (U₀).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 S))
    Nonempty (Stack.GenusZeroStableMap Y 0
      (stableMapHomologyClass Y Unit (fun _ => Point.continuousMap u)) U₀) := by
  letI : LocallyOfFiniteType (U₀).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 S))
  let π := ProjectiveSpace.toBase (Fin 2) S
  have hw : u.left ≫ Y.hom = π ≫ 𝟙 S := u.w.trans (Category.comp_id π).symm
  haveI : PrestableFamily π := relativeLinePrestable S
  let C : PointedPrestableFamily S 0 :=
    ⟨ProjectiveSpace (Fin 2) S, π, (fun i => Fin.elim0 i : Fin 0 → (S ⟶ ProjectiveSpace (Fin 2) S)),
      fun i => Fin.elim0 i, fun i j _ => Fin.elim0 i, fun i => Fin.elim0 i⟩
  let M : PrestableMap (pullback.snd Y.hom (𝟙 S)) 0 :=
    ⟨C, pullback.lift u.left π hw, pullback.lift_snd _ _ _⟩
  let ξ : Stack.MarkedMapObject Y.hom (𝟙 S) 0 :=
    ⟨⟨M, show Stack.GenusZero M.curve.toBase from relativeLineGenusZero S⟩⟩
  have he : M.map ≫ pullback.fst Y.hom (𝟙 S) = u.left := pullback.lift_fst _ _ _
  have hs : M.IsStableMap := by
    refine M.isStableMap_of_iso_projectiveLine_of_not_subsingleton
      (p1IsoProjectiveLine ℂ) (p1IsoProjectiveLine_hom_over ℂ) ?_
    intro hc
    apply h
    rw [← he, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
    exact hc.image _
  refine ⟨⟨⟨ξ,hs⟩,?_⟩⟩
  apply Set.eq_univ_of_forall
  intro t
  apply (Stack.mem_markedMapDegreeLocus_iff Y.left Y.hom 0 U₀ _ ξ _ t).mpr
  refine ⟨connectedComponent t,⟨t,rfl⟩,mem_connectedComponent,?_⟩
  intro s _
  refine (complexFiberClass_eq_markedMapFibreDegree Y.left Y.hom U₀ 0 ξ s).symm.trans ?_
  refine fiberHomologyEquality Y.left Y.hom S (𝟙 S) u.left hw ξ
    (Iso.refl _) (Category.id_comp _) ((Category.id_comp _).trans he) s u ?_
  have hid : s.left = 𝟙 S := (Category.comp_id s.left).symm.trans s.w
  rw [hid,pullback.map_id]
  exact (Category.id_comp u.left).symm

end HodgeAtoms
