module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.genus_zero_stable_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.marked_map_degree_locus.api.mem_iff
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class_eq_marked_map_fibre_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_pullback_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite.fiber_class_eq_stable_class.fiber_homology_equality.projective_line_fiber_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.line_pointed_family
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_distinguished_insertions.seidel_neck_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_distinguished_insertions.complex_point_eq
import TauCeti.AlgebraicGeometry.Curves.StableMaps.ProjectiveLine

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack
local notation "Pt" => Spec (CommRingCat.of ℂ)
local notation "pt₀" => Over.mk (𝟙 Pt)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Pt)

private theorem seidelLineFiber (Y : Over Pt) (s : Pline ⟶ Y)
    (ξ : MarkedMapObject Y.hom (𝟙 Pt) 2)
    (e : (Pline).left ≅ ξ.of.obj.curve.total)
    (hb : e.hom ≫ ξ.of.obj.curve.toBase = (Pline).hom)
    (hm : e.hom ≫ ξ.of.obj.map ≫ pullback.fst Y.hom (𝟙 Pt) = s.left) :
    letI : LocallyOfFiniteType (pt₀).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 Pt))
    markedMapDegreeLocus Y.left Y.hom 2 pt₀ inferInstance ξ
      (stableMapHomologyClass Y Unit (fun _ => Point.continuousMap s)) = Set.univ := by
  let : LocallyOfFiniteType (pt₀).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 Pt))
  apply Set.eq_univ_of_forall
  intro t
  refine (mem_markedMapDegreeLocus_iff Y.left Y.hom 2 pt₀ inferInstance ξ _ t).mpr
    ⟨connectedComponent t, ⟨t, rfl⟩, mem_connectedComponent, ?_⟩
  intro x _
  have hx : x = 𝟙 pt₀ := by
    apply Over.OverMorphism.ext
    exact (Category.comp_id _).symm.trans (Over.w x)
  subst x
  refine (complexFiberClass_eq_markedMapFibreDegree Y.left Y.hom pt₀ 2 ξ (𝟙 pt₀)).symm.trans ?_
  obtain ⟨q, hq, _⟩ := markedMapPullback_exists Y 2
  obtain ⟨hp, _, he⟩ := hq (𝟙 pt₀) ξ
  let u := q (𝟙 pt₀) ξ
  have : IsIso u := hp.isIso_fst_of_isIso (inferInstanceAs (IsIso (𝟙 Pt)))
  let Z := (markedMapPull Y.hom 2 (𝟙 pt₀)).obj ξ
  have hw : u ≫ ξ.of.obj.curve.toBase = Z.of.obj.curve.toBase :=
    hp.w.trans (Category.comp_id _)
  refine projectiveLineFiberClass Y pt₀ 2 ξ (𝟙 pt₀) s (e ≪≫ (asIso u).symm) ?_ ?_
  · change (e.hom ≫ inv u) ≫ Z.of.obj.curve.toBase = _
    rw [← hw, Category.assoc, IsIso.inv_hom_id_assoc]
    exact hb
  · change (e.hom ≫ inv u) ≫ Z.of.obj.map ≫ pullback.fst Y.hom (𝟙 Pt) = _
    rw [← show u ≫ ξ.of.obj.map ≫ pullback.fst Y.hom (𝟙 Pt) =
      Z.of.obj.map ≫ pullback.fst Y.hom (𝟙 Pt) from he, Category.assoc, IsIso.inv_hom_id_assoc]
    exact hm

/-- A map of the projective line separating two specified points gives a stable
two-marked map with the singleton component degree. -/
@[blueprint "HodgeAtoms.seidelStableLine"]
theorem seidelStableLine (Y : Over Pt) [LocallyOfFiniteType Y.hom] (s : Pline ⟶ Y)
    (x y : ComplexPoint Pline) (hne : x ≫ s ≠ y ≫ s) :
    letI : LocallyOfFiniteType (pt₀).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 Pt))
    ∃ F : GenusZeroStableMap Y 2 (stableMapHomologyClass Y Unit
        (fun _ => Point.continuousMap s)) pt₀,
      F.toStableMap.obj.of.obj.ev 0 ≫ pullback.fst Y.hom (𝟙 Pt) = (x ≫ s).left ∧
      F.toStableMap.obj.of.obj.ev 1 ≫ pullback.fst Y.hom (𝟙 Pt) = (y ≫ s).left := by
  let : LocallyOfFiniteType (pt₀).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 Pt))
  let P := seidelNeckFamily x y (fun h => hne (congrArg (· ≫ s) h))
  have hw : s.left ≫ Y.hom = (Pline).hom ≫ 𝟙 Pt :=
    (Over.w s).trans (Category.comp_id _).symm
  let F : PrestableMap (pullback.snd Y.hom (𝟙 Pt)) 2 :=
    ⟨P, pullback.lift s.left (Pline).hom hw, pullback.lift_snd _ _ _⟩
  let π := pullback.fst Y.hom (𝟙 Pt)
  have hf : F.map ≫ π = s.left := pullback.lift_fst _ _ _
  have he₀ : F.ev 0 ≫ π = (x ≫ s).left := by
    rw [← F.marking_comp_map, Category.assoc, hf]
    rfl
  have he₁ : F.ev 1 ≫ π = (y ≫ s).left := by
    rw [← F.marking_comp_map, Category.assoc, hf]
    rfl
  have hnon : ¬ (Set.range F.map).Subsingleton := by
    intro h
    apply hne
    apply complexPoint_eq_of_underlying_eq
    have he (z : ComplexPoint Y) : z.underlying = z.left (IsLocalRing.closedPoint ℂ) :=
      SpecToEquivOfLocalRing_apply_fst Y.left (CommRingCat.of ℂ) z.left
    rw [he, he (y ≫ s), ← he₀, ← he₁, ← F.marking_comp_map, ← F.marking_comp_map]
    exact congrArg π (h ⟨_, rfl⟩ ⟨_, rfl⟩)
  have hs : F.IsStableMap :=
    F.isStableMap_of_iso_projectiveLine_of_not_subsingleton (p1IsoProjectiveLine ℂ)
      (p1IsoProjectiveLine_hom_over ℂ) hnon
  let ξ : MarkedMapObject Y.hom (𝟙 Pt) 2 := ⟨⟨F, p1_genusZero ℂ⟩⟩
  exact ⟨⟨⟨ξ, stableMapObjectProperty_prop_iff.mpr hs⟩, seidelLineFiber Y s ξ
    (Iso.refl _) (Category.id_comp _) ((Category.id_comp _).trans hf)⟩, he₀, he₁⟩

end HodgeAtoms
