module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.chart_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.open_charts
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module.api
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.dm_relative_derivation_descent_tools

public section

open CategoryTheory CategoryTheory.Sheaf Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack

universe u

namespace HodgeAtoms

/-- The étale charts with affine scheme over a chart of a Deligne–Mumford stack form a covering
sieve of it. -/
theorem exists_dmAffineChart_sieve {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (W : SchemeChartEtaleObjectData X.toSchPseudofunctor) :
    ∃ S ∈ etaleTopology X.toSchPseudofunctor W.object,
      ∀ ⦃A : AlgebraicSpaceEtaleObject X.toSchPseudofunctor⦄ (a : A ⟶ W.object), S a →
        ∃ (W' : SchemeChartEtaleObjectData X.toSchPseudofunctor) (_ : IsAffine W'.U)
          (π : W'.object ⟶ W.object) (g : A ⟶ W'.object), g ≫ π = a := by
  let S : Sieve W.object :=
    { arrows := fun A a =>
        ∃ (W' : SchemeChartEtaleObjectData X.toSchPseudofunctor) (_ : IsAffine W'.U)
          (π : W'.object ⟶ W.object) (g : A ⟶ W'.object), g ≫ π = a
      downward_closed := by
        rintro A B a ⟨W', hW', π, g, hg⟩ k
        exact ⟨W', hW', π, k ≫ g, by rw [Category.assoc, hg]⟩ }
  refine ⟨S, ?_, fun A a ha => ha⟩
  refine etaleTopology_sieve_mem_of_pointSurj (fun A a _ => etaleSiteHom_isEtale X hX a)
    (fun x => ?_)
  obtain ⟨r, rfl⟩ := Points.exists_rep x
  let s : r.S ⟶ W.U := W.chart.hom.hom.app (op r.S) r.x
  obtain ⟨K, hK, ⟨eK⟩⟩ := r.isSpecOfField
  let : Field K := hK.toField
  have hpt : Subsingleton r.S := by
    have : Subsingleton (Spec K) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
    exact eK.hom.homeomorph.injective.subsingleton
  have hne : Nonempty r.S := by
    have : Nonempty (Spec K) := inferInstanceAs (Nonempty (PrimeSpectrum K))
    exact ⟨eK.inv.base (Classical.arbitrary (Spec K))⟩
  obtain ⟨x0⟩ := hne
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (X := W.U) (x := s.base x0)
    (U := ⊤) trivial
  have hrange : Set.range s.base ⊆ Set.range U.ι.base := by
    rintro _ ⟨y, rfl⟩
    rw [Subsingleton.elim y x0, Scheme.Opens.range_ι]
    exact hxU
  let s' : r.S ⟶ U := IsOpenImmersion.lift U.ι s hrange
  have hs' : s' ≫ U.ι = s := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨W', π, e, hπ, -⟩ := exists_dmChart_over hX W U.ι
  have hW' : IsAffine W'.U := by
    have : IsAffine U := hU
    exact IsAffine.of_isIso e.hom
  let z : W'.object.V.obj.obj (op r.S) := W'.chart.inv.hom.app (op r.S) (s' ≫ e.inv)
  refine ⟨W'.object, π, ⟨W', hW', π, 𝟙 _, Category.id_comp _⟩,
    Points.mk ⟨r.S, r.isSpecOfField, z⟩, ?_⟩
  have hz : (EtaleSiteHom.φ π).hom.app (op r.S) z = r.x := by
    have h' : AlgSpace.ofScheme.map (dmEtaleChartMap π) =
        W'.chart.inv ≫ π.φ ≫ W.chart.hom := by
      rw [dmEtaleChartMap_def, Functor.map_preimage]
    have h'' : W'.chart.inv.hom ≫ π.φ.hom ≫ W.chart.hom.hom = yoneda.map (dmEtaleChartMap π) := by
      have h3 := congrArg InducedCategory.Hom.hom h'
      rw [AlgSpace.ofScheme_map_hom] at h3
      exact h3.symm
    have h4 : W.chart.hom.hom.app (op r.S) ((EtaleSiteHom.φ π).hom.app (op r.S) z) =
        W.chart.hom.hom.app (op r.S) r.x := by
      have h5 := congr($(h'').app (op r.S) (s' ≫ e.inv))
      refine h5.trans ?_
      change (s' ≫ e.inv) ≫ dmEtaleChartMap π = s
      rw [hπ, Category.assoc, e.inv_hom_id_assoc, hs']
    have e0 : W.chart.hom.hom ≫ W.chart.inv.hom = 𝟙 _ :=
      congrArg InducedCategory.Hom.hom W.chart.hom_inv_id
    have h6 := congrArg (W.chart.inv.hom.app (op r.S)) h4
    have e1 : ∀ t : W.object.V.obj.obj (op r.S),
        W.chart.inv.hom.app (op r.S) (W.chart.hom.hom.app (op r.S) t) = t :=
      fun t => congr($(e0).app (op r.S) t)
    rw [e1, e1] at h6
    exact h6
  rw [Points.map_mk]
  exact congrArg (fun t => Points.mk (F := W.object.V.obj) ⟨r.S, r.isSpecOfField, t⟩) hz

/-- A point of the inverse image of a chart of `X` locally lifts to an affine chart over it. -/
theorem exists_dmAffineChart_lift {F X : StackInGroupoids.{u}} (i : StackInGroupoids.Hom F X)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (W : SchemeChartEtaleObjectData X.toSchPseudofunctor)
    {V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor}
    (q : ((inducedEtaleGeometricMorphism i hX hF).L.obj ((presheafToSheaf
      (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj (yoneda.obj W.object))).obj.obj
        (op V)) :
    ∃ R ∈ etaleTopology F.toSchPseudofunctor V, ∀ ⦃V' : AlgebraicSpaceEtaleObject
        F.toSchPseudofunctor⦄ (v : V' ⟶ V), R v →
      ∃ (W' : SchemeChartEtaleObjectData X.toSchPseudofunctor) (_ : IsAffine W'.U)
        (π : W'.object ⟶ W.object)
        (q' : ((inducedEtaleGeometricMorphism i hX hF).L.obj ((presheafToSheaf
          (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
            (yoneda.obj W'.object))).obj.obj (op V')),
        ((inducedEtaleGeometricMorphism i hX hF).L.map ((presheafToSheaf
            (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).map
              (yoneda.map π))).hom.app (op V') q' =
          ((inducedEtaleGeometricMorphism i hX hF).L.obj ((presheafToSheaf
            (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
              (yoneda.obj W.object))).obj.map v.op q := by
  obtain ⟨S, hS, hf⟩ := exists_dmAffineChart_sieve hX W
  obtain ⟨R, hR, h⟩ := inverseImage_representable_locally_lifts
    (inducedEtaleGeometricMorphism i hX hF) hS q
  refine ⟨R, hR, fun V' v hv => ?_⟩
  obtain ⟨A, a, ha, p', hp'⟩ := h v hv
  obtain ⟨W', hW', π, g, hg⟩ := hf a ha
  refine ⟨W', hW', π, ((inducedEtaleGeometricMorphism i hX hF).L.map ((presheafToSheaf
    (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).map (yoneda.map g))).hom.app
      (op V') p', ?_⟩
  rw [← hp', ← hg, yoneda.map_comp, Functor.map_comp, Functor.map_comp]
  rfl

end HodgeAtoms
