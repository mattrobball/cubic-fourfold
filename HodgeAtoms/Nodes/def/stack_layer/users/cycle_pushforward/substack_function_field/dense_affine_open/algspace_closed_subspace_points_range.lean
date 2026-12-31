module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.points_topology
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.algspace_closed_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.atlas_common_refinement.etale_atlas_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.etale_atlas_points_surjective

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Every closed subset of the point space of an algebraic space is the range on points of a
closed immersion from an algebraic space. -/
@[blueprint "algspace_closed_subspace_points_range"]
theorem algSpace_closedSubspace_pointsRange
    {M : AlgSpace.{u}} (T : Set (Points M.obj)) (hT : IsClosed T) :
    ∃ (Z : AlgSpace.{u}) (i : Z.obj ⟶ M.obj),
      MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion i ∧
      Set.range (Points.map i) = T := by
  classical
  -- Step 1: Pick an étale atlas `a : h_U ⟶ M` and take the reduced closed subscheme `U_Z` on
  -- the preimage `T_U` of `T` in `U`.
  obtain ⟨U, a, ha⟩ := M.property.exists_etaleAtlas
  let hr : yoneda.relativelyRepresentable a := ha.relativelyRepresentable
  have ha_cont : Continuous (fun y : U => Points.map a (schemePoint U y)) :=
    continuous_iff_coinduced_le.mpr
      (le_iSup₂ (f := fun (V : Scheme.{u}) (u : yoneda.obj V ⟶ M.obj) =>
        TopologicalSpace.coinduced (fun y : V => Points.map u (schemePoint V y)) inferInstance) U a)
  let T_U : TopologicalSpace.Closeds U :=
    ⟨(fun y : U => Points.map a (schemePoint U y)) ⁻¹' T, hT.preimage ha_cont⟩
  let U_Z : Scheme.{u} := (Scheme.IdealSheafData.vanishingIdeal T_U).subscheme
  let i : U_Z ⟶ U := (Scheme.IdealSheafData.vanishingIdeal T_U).subschemeι
  have hi_closed : IsClosedImmersion i := inferInstance
  have hi_mono : Mono i := inferInstance
  have hUZ_red : AlgebraicGeometry.IsReduced U_Z := inferInstance
  have hrange_i : Set.range i = (T_U : Set U) := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  let a₀ : yoneda.obj U_Z ⟶ M.obj := yoneda.map i ≫ a
  have hsat : ∃ t : hr.pullback a₀ ⟶ U_Z, t ≫ i = hr.fst' a₀ := by
    have het : Etale (hr.snd a₀) := ha.etale_snd _
    have hred : AlgebraicGeometry.IsReduced (hr.pullback a₀) :=
      isReduced_of_smooth (hr.snd a₀)
    have hrange_sub : Set.range (hr.fst' a₀) ⊆ (T_U : Set U) := by
      rintro _ ⟨y, rfl⟩
      change Points.map a (schemePoint U (hr.fst' a₀ y)) ∈ T
      have hcomm : yoneda.map (hr.fst' a₀) ≫ a =
          yoneda.map (hr.snd a₀ ≫ i) ≫ a := by
        rw [hr.map_fst', hr.w, yoneda.map_comp, Category.assoc]
      have hpt : Points.map a (schemePoint U (hr.fst' a₀ y)) =
          Points.map a (schemePoint U (i (hr.snd a₀ y))) := by
        calc Points.map a (schemePoint U (hr.fst' a₀ y))
            = Points.map (yoneda.map (hr.fst' a₀) ≫ a)
                (schemePoint _ y) := by
              rw [pointsMap_comp, schemePoint_map]
          _ = Points.map (yoneda.map (hr.snd a₀ ≫ i) ≫ a)
                (schemePoint _ y) := by rw [hcomm]
          _ = Points.map a (schemePoint U (i (hr.snd a₀ y))) := by
              rw [pointsMap_comp, schemePoint_map, Scheme.Hom.comp_apply]
      rw [hpt]
      have hmem : i (hr.snd a₀ y) ∈ (T_U : Set U) := by
        rw [← hrange_i]
        exact ⟨_, rfl⟩
      exact hmem
    refine ⟨IsClosedImmersion.lift i (hr.fst' a₀) ?_,
      IsClosedImmersion.lift_fac _ _ _⟩
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset _ hrange_sub
  have hsm : MorphismProperty.presheaf @Smooth a :=
    MorphismProperty.relative_monotone (F := yoneda)
      (show @Etale.{u} ≤ @Smooth from fun _ _ f hf => by have := hf; infer_instance) a ha.etale
  obtain ⟨Z, ι_hom, a_Z, hclosed, hpb, -⟩ := algSpace_closedDescent
    (M := M) a hsm ha.surjective i hsat
  have ha_Z := etaleAtlas_baseChange hpb.flip ha
  have ha_Z_eq := hpb.w
  refine ⟨Z, ι_hom, hclosed, ?_⟩
  · -- `Set.range (Points.map ι_hom) = T`.
    ext t
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨uz, rfl⟩ := etale_atlas_points_surjective Z a_Z ha_Z z
      rw [← pointsMap_comp, ha_Z_eq, pointsMap_comp, schemePoint_map]
      have hmem : i uz ∈ (T_U : Set U) := by
        rw [← hrange_i]
        exact ⟨uz, rfl⟩
      exact hmem
    · intro ht
      obtain ⟨u, rfl⟩ := etale_atlas_points_surjective M a ha t
      have hu : u ∈ Set.range i := by
        rw [hrange_i]
        exact ht
      obtain ⟨uz, rfl⟩ := hu
      refine ⟨Points.map a_Z (schemePoint U_Z uz), ?_⟩
      rw [← pointsMap_comp, ha_Z_eq, pointsMap_comp, schemePoint_map]

end HodgeAtoms.Stack
