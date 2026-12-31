module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_etale_object_data
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_etale_global_sections.implementation
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_charts_coversTop
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.sections_from_frame
import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover

/-!
# Étale scheme charts on which a vector bundle has a frame

A finite locally free module on a Deligne–Mumford stack has frames on a family of étale scheme
charts which cover the stack. No condition on the rank is needed: the number of sections in the
frame depends on the chart.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A finite locally free module `N` on a Deligne–Mumford stack has a family of étale scheme charts
covering the stack, and on each chart finitely many compatible sections whose pullbacks to every
test object over the chart form a basis of the module there. -/
theorem exists_schemeChart_frames {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (N : StackFiniteLocallyFreeModule Y) :
    ∃ (I : Type (u + 1)) (A : I → SchemeChartEtaleObjectData Y.toSchPseudofunctor),
      (etaleTopology Y.toSchPseudofunctor).CoversTop (fun i => (A i).object) ∧
      ∀ i, ∃ (ρ : ℕ) (s : Fin ρ → ModuleCat.sectionsSubmodule
          (etaleSectionsFunctor N.carrier (A i).object)),
        ∀ (j : (A i).object.V.obj.Elements) (x : Y.toSchPseudofunctor.CoGrothendieck)
          (φ : x ⟶ etaleElemToCoGroth (A i).object j),
          ∃ b : Module.Basis (Fin ρ)
              ((TauCeti.SheafOfModules.ringCatSheaf
                (StackBigFlatSite.structureSheaf Y.toSchPseudofunctor Y.isGroupoid)).obj.obj (op x))
              (N.carrier.val.obj (op x)),
            ∀ k, b k = (N.carrier.val.map φ.op).hom ((s k).1 j) := by
  obtain ⟨U₀, p₀, hEt₀, hSurj₀⟩ := hY.exists_etale_atlas
  obtain ⟨𝒱, h𝒱⟩ := (Scheme.Modules.isFiniteLocallyFree_iff_exists_openCover
    (N.pullback (schemePointObject p₀)).obj).mp (N.pullback (schemePointObject p₀)).property
  refine ⟨ULift.{u + 1} 𝒱.I₀, fun j =>
    { object := atlasOpenChart U₀ p₀ hEt₀ (𝒱.X j.down) (𝒱.f j.down) (𝒱.map_prop j.down)
      U := 𝒱.X j.down
      chart := eqToIso (atlasOpenChart_V U₀ p₀ hEt₀ (𝒱.X j.down) (𝒱.f j.down)
        (𝒱.map_prop j.down)) }, ?_, fun j => ?_⟩
  · exact atlas_open_charts_coversTop hY U₀ p₀ hEt₀ hSurj₀ (ULift.{u + 1} 𝒱.I₀)
      (fun j => 𝒱.X j.down) (fun j => 𝒱.f j.down) (fun j => 𝒱.map_prop j.down) (fun t => by
        obtain ⟨j, w, hw⟩ := 𝒱.exists_eq t
        exact ⟨ULift.up j, w, hw⟩)
  · obtain ⟨I, hI, ⟨e⟩⟩ := h𝒱 j.down
    haveI hFI : Finite I := hI
    haveI : Fintype I := Fintype.ofFinite I
    let e' : ((FiniteLocallyFreeSheaf.pullback (𝒱.f j.down)).obj
        (N.pullback (schemePointObject p₀))).obj ≅
        (FiniteLocallyFreeSheaf.free (𝒱.X j.down) I).obj :=
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj _ _) ≪≫ e ≪≫
        (eqToIso (FiniteLocallyFreeSheaf.free_obj _ _)).symm
    exact ⟨Nat.card I, sections_from_frame N (Nat.card I) U₀ p₀ hEt₀ (𝒱.X j.down) (𝒱.f j.down)
      (𝒱.map_prop j.down) I hFI ((Fintype.equivFin I).trans
        (Equiv.cast (congrArg Fin (Nat.card_eq_fintype_card).symm)))
      ⟨ObjectProperty.isoMk _ e'⟩⟩

end HodgeAtoms.Stack
