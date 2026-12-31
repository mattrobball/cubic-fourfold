module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.conormal_atlas_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.marked_map_iso

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Nodes.def.stack_layer.slice_extension

namespace HodgeAtoms

/-- An isomorphism of the source curves over the same complex scheme respecting all
markings and the maps to the target gives an isomorphism in the stable-map stack. -/
theorem stableMapIso_of_totalIso (V : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over))
    {T : Scheme.{0}} (u v : (stableMapDMRealization V n β).X.toSchPseudofunctor.obj ⟨op T⟩)
    (hs : eqToHom u.2.symm ≫ u.1.base.hom = eqToHom v.2.symm ≫ v.1.base.hom)
    (e : u.1.fiber.obj.of.obj.curve.total ≅ v.1.fiber.obj.of.obj.curve.total)
    (hπ : e.hom ≫ v.1.fiber.obj.of.obj.curve.toBase ≫ eqToHom v.2 =
      u.1.fiber.obj.of.obj.curve.toBase ≫ eqToHom u.2)
    (hm : ∀ i, eqToHom u.2.symm ≫ u.1.fiber.obj.of.obj.curve.marking i ≫ e.hom =
      eqToHom v.2.symm ≫ v.1.fiber.obj.of.obj.curve.marking i)
    (hf : e.hom ≫ v.1.fiber.obj.of.obj.map ≫ pullback.fst V.structureMap v.1.base.hom =
      u.1.fiber.obj.of.obj.map ≫ pullback.fst V.structureMap u.1.base.hom) :
    Nonempty (u ≅ v) := by
  let P := degreeStableMapProperty V n β
  let : P.IsClosedUnderMapObj :=
    ((arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange.{0} V n).1 β).choose_spec.2.2
  let F := P.fullsubcategory
  have present (a : (totalProj F).Fiber T) :
      ∃ (s : T ⟶ Spec (.of ℂ)) (x : F.obj ⟨op (Over.mk s)⟩),
        SliceExtension.mk (F := F) s x = a :=
    ⟨_, _, SliceExtension.mk_eta a⟩
  revert hs e
  obtain ⟨s, x, rfl⟩ := present u
  obtain ⟨t, y, rfl⟩ := present v
  intro hs
  change 𝟙 T ≫ s = 𝟙 T ≫ t at hs
  rw [Category.id_comp, Category.id_comp] at hs
  subst t
  intro e hπ hm hf
  have hbase : e.hom ≫ y.obj.of.obj.curve.toBase = x.obj.of.obj.curve.toBase := by
    exact (congrArg (fun f : y.obj.of.obj.curve.total ⟶ T => e.hom ≫ f)
      (Category.comp_id y.obj.of.obj.curve.toBase).symm).trans
        (hπ.trans (Category.comp_id x.obj.of.obj.curve.toBase))
  have hmark : ∀ i, x.obj.of.obj.curve.marking i ≫ e.hom = y.obj.of.obj.curve.marking i := by
    intro i
    specialize hm i
    change 𝟙 T ≫ x.obj.of.obj.curve.marking i ≫ e.hom = 𝟙 T ≫ y.obj.of.obj.curve.marking i at hm
    rwa [Category.id_comp, Category.id_comp] at hm
  obtain ⟨i, -⟩ := markedMapIso_of_totalIso x.obj y.obj e hbase hmark hf
  have j : x ≅ y := ObjectProperty.isoMk _ i
  exact ⟨sliceExtension_mk_iso (F := F) (g := s) j⟩

end HodgeAtoms
