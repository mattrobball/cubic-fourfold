module

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.cartesian_chart_lift
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.chart_family
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.chart_affine
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.chart_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.inverse_points
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_chart_cover_dense
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_finite_locally_free_of_affine_chart_sections_finite_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_point_injective

/-!
# Affine charts of a stack over affine charts of another, around a point
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option autoImplicit false

/-- Let `f` be a map of Deligne–Mumford stacks. Every étale chart of its source is covered by arrows which
factor through affine charts lying over affine charts of its target. -/
theorem exists_affine_sectionPair_cover {X' X : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X' X)
    (hX' : IsDeligneMumford X') (hX : IsDeligneMumford X)
    (Z : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor) :
    ∃ R ∈ etaleTopology X'.toSchPseudofunctor Z, ∀ ⦃V : AlgebraicSpaceEtaleObject
        X'.toSchPseudofunctor⦄ (v : V ⟶ Z), R v →
      ∃ (D : SchemeChartEtaleObjectData X'.toSchPseudofunctor) (_ : IsAffine D.U)
        (r : D.object ⟶ Z) (g : V ⟶ D.object)
        (W : SchemeChartEtaleObjectData X.toSchPseudofunctor) (_ : IsAffine W.U)
        (_ : ((sectionPairFunctor f hX hX').obj W.object).obj.obj (op D.object)), g ≫ r = v := by
  obtain ⟨R₀, hR₀, h₀⟩ := exists_dmChartFunctions_cover f hX hX' (n := 0) Z Fin.elim0
  refine exists_covering_of_covering _ hR₀ _ fun V₀ v₀ hv₀ => ?_
  obtain ⟨W₀, q₀, -, -⟩ := h₀ v₀ hv₀
  obtain ⟨R₁, hR₁, h₁⟩ := exists_dmAffineChart_lift f hX hX' W₀ q₀
  refine exists_covering_of_covering _ hR₁ (fun V v => ∃ (D : SchemeChartEtaleObjectData
      X'.toSchPseudofunctor) (_ : IsAffine D.U) (r : D.object ⟶ Z) (g : V ⟶ D.object)
      (W : SchemeChartEtaleObjectData X.toSchPseudofunctor) (_ : IsAffine W.U)
      (_ : ((sectionPairFunctor f hX hX').obj W.object).obj.obj (op D.object)), g ≫ r = v ≫ v₀)
    fun V₁ v₁ hv₁ => ?_
  obtain ⟨W, hW, -, q₁, -⟩ := h₁ v₁ hv₁
  obtain ⟨m, -⟩ := dmSectionPairPoint_surjective f hX hX' W.object V₁ q₁
  have := schemeChart_coverDense X'.toSchPseudofunctor
  have hcover := Functor.IsCoverDense.is_cover
    (G := inducedFunctor (fun Q : SchemeChartEtaleObjectData X'.toSchPseudofunctor => Q.object))
    (K := etaleTopology X'.toSchPseudofunctor) V₁
  refine exists_covering_of_covering _ hcover (fun V v => ∃ (D : SchemeChartEtaleObjectData
      X'.toSchPseudofunctor) (_ : IsAffine D.U) (r : D.object ⟶ Z) (g : V ⟶ D.object)
      (W : SchemeChartEtaleObjectData X.toSchPseudofunctor) (_ : IsAffine W.U)
      (_ : ((sectionPairFunctor f hX hX').obj W.object).obj.obj (op D.object)),
        g ≫ r = (v ≫ v₁) ≫ v₀)
    fun V₂ v₂ hv₂ => ?_
  obtain ⟨⟨D₀, l, π₀, fac⟩⟩ := hv₂
  obtain ⟨S, hS, hf⟩ := exists_dmAffineChart_sieve hX' D₀
  refine ⟨S.pullback l, (etaleTopology X'.toSchPseudofunctor).pullback_stable l hS, fun V v hv => ?_⟩
  obtain ⟨D, hD, π, g, hg⟩ := hf (v ≫ l) hv
  let ρ : D.object ⟶ V₁ := π ≫ π₀
  refine ⟨D, hD, ρ ≫ v₁ ≫ v₀, g, W, hW,
    ((sectionPairFunctor f hX hX').obj W.object).obj.map ρ.op m, ?_⟩
  change g ≫ (π ≫ π₀) ≫ v₁ ≫ v₀ = ((v ≫ v₂) ≫ v₁) ≫ v₀
  rw [← fac]
  change g ≫ (π ≫ π₀) ≫ v₁ ≫ v₀ = ((v ≫ l ≫ π₀) ≫ v₁) ≫ v₀
  simp only [Category.assoc]
  rw [reassoc_of% hg]

/-- A covering sieve of a chart hits every point of the chart scheme: if its members factor through
charts, one of those charts has a point over the given one. -/
theorem exists_chart_point_of_mem {Z : StackInGroupoids.{u}} (hZ : IsDeligneMumford Z)
    (W : SchemeChartEtaleObjectData Z.toSchPseudofunctor) {R : Sieve W.object}
    (hR : R ∈ etaleTopology Z.toSchPseudofunctor W.object) (p : W.U) :
    ∃ (V : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor) (v : V ⟶ W.object), R v ∧
      ∀ (D : SchemeChartEtaleObjectData Z.toSchPseudofunctor) (r : D.object ⟶ W.object)
        (g : V ⟶ D.object), g ≫ r = v → ∃ δ : D.U, dmEtaleChartMap r δ = p := by
  obtain ⟨V, v, hv, y, hy⟩ := etaleTopology_pointSurj_of_mem Z hZ hR
    (Points.map W.chart.inv.hom (schemePoint W.U p))
  refine ⟨V, v, hv, fun D r g hg => ?_⟩
  obtain ⟨δ, hδ⟩ := exists_schemePoint_eq D.U (Points.map (g.φ.hom ≫ D.chart.hom.hom) y)
  refine ⟨δ, schemePoint_injective W.U ?_⟩
  obtain ⟨a, rfl⟩ := Points.exists_rep y
  have hgr : g.φ.hom ≫ r.φ.hom = v.φ.hom := congrArg (fun k => k.φ.hom) hg
  have e : D.chart.hom.hom ≫ D.chart.inv.hom = 𝟙 _ :=
    congrArg (fun k => k.hom) D.chart.hom_inv_id
  have e' : W.chart.inv.hom ≫ W.chart.hom.hom = 𝟙 (yoneda.obj W.U) :=
    congrArg (fun k => k.hom) W.chart.inv_hom_id
  have hm : (g.φ.hom ≫ D.chart.hom.hom) ≫ yoneda.map (dmEtaleChartMap r) =
      v.φ.hom ≫ W.chart.hom.hom := by
    rw [yoneda_map_dmEtaleChartMap, ← hgr]
    change (g.φ.hom ≫ D.chart.hom.hom) ≫ D.chart.inv.hom ≫ r.φ.hom ≫ W.chart.hom.hom = _
    simp only [Category.assoc]
    exact congrArg (fun m => g.φ.hom ≫ m) ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun m => m ≫ r.φ.hom ≫ W.chart.hom.hom) e).trans (Category.id_comp _)))
  have hp : Points.map W.chart.hom.hom (Points.map W.chart.inv.hom (schemePoint W.U p)) =
      schemePoint W.U p := by
    obtain ⟨b, hb⟩ := Points.exists_rep (schemePoint W.U p)
    rw [← hb, Points.map_mk, Points.map_mk]
    exact congrArg (fun k : yoneda.obj W.U ⟶ yoneda.obj W.U =>
      Points.mk (F := yoneda.obj W.U) ⟨b.S, b.isSpecOfField, k.app _ b.x⟩) e'
  rw [← schemePoint_map, hδ, ← hp, ← hy]
  simp only [Points.map_mk]
  exact congrArg (fun k : V.V.obj ⟶ yoneda.obj W.U =>
    Points.mk (F := yoneda.obj W.U) ⟨a.S, a.isSpecOfField, k.app _ a.x⟩) hm

/-- Let `f` be a map of Deligne–Mumford stacks. Around every point of an étale chart of its source there
is an affine étale chart over it which lies over an affine étale chart of the target of `f`. -/
theorem exists_affine_sectionPair_at_point {X' X : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X' X) (hX' : IsDeligneMumford X') (hX : IsDeligneMumford X)
    (Z : SchemeChartEtaleObjectData X'.toSchPseudofunctor) (p : Z.U) :
    ∃ (D : SchemeChartEtaleObjectData X'.toSchPseudofunctor) (_ : IsAffine D.U)
      (r : D.object ⟶ Z.object) (δ : D.U)
      (W : SchemeChartEtaleObjectData X.toSchPseudofunctor) (_ : IsAffine W.U)
      (_ : ((sectionPairFunctor f hX hX').obj W.object).obj.obj (op D.object)),
      dmEtaleChartMap r δ = p := by
  obtain ⟨R, hR, h⟩ := exists_affine_sectionPair_cover f hX' hX Z.object
  obtain ⟨V, v, hv, hp⟩ := exists_chart_point_of_mem hX' Z hR p
  obtain ⟨D, hD, r, g, W, hW, m, hg⟩ := h v hv
  obtain ⟨δ, hδ⟩ := hp D r g hg
  exact ⟨D, hD, r, δ, W, hW, m, hδ⟩

end HodgeAtoms
