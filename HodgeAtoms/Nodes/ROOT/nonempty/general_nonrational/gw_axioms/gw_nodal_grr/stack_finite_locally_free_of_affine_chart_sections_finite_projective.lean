module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.slice_restriction_quasicoherent
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart
public import HodgeAtoms.Nodes.def.stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api.representedGlobalSectionsEvaluation_transport
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
import HodgeAtoms.Nodes.def.stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation_public.isRepresentableEtale_of_presheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.yoneda_dimension
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFreeLocal
import StacksFrontier.RingTheory.Module.LocallyFree.SheafBridge
import StacksFrontier.AlgebraicGeometry.Flatness.Flattening.FiniteLocallyFreeNeighbourhoods
import StacksFrontier.AlgebraicGeometry.RegularImmersion.ConormalLocallyFree
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.CategoryTheory.Sites.CoversTop.Basic
import Mathlib.CategoryTheory.Sites.Over
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Localization.Away.Basic

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Every point of the represented presheaf of a scheme is the scheme point of some point of
the scheme. -/
theorem exists_schemePoint_eq (A : Scheme.{u}) (x : Points (yoneda.obj A)) :
    ∃ s : A, schemePoint A s = x := by
  induction x using Points.ind with
  | mk a =>
    obtain ⟨K, hK, ⟨e⟩⟩ := a.isSpecOfField
    let _ : Field (K : Type u) := hK.toField
    let e : a.S ≅ Spec (CommRingCat.of K) := e
    let xK : Spec (CommRingCat.of K) ⟶ A := e.inv ≫ a.x
    have hmk : Points.mk (F := yoneda.obj A) ⟨a.S, a.isSpecOfField, a.x⟩ =
        Points.mk (F := yoneda.obj A)
          ⟨Spec (CommRingCat.of K),
            IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField (K : Type u)),
            xK⟩ := by
      apply Points.sound
      refine ⟨a.S, a.isSpecOfField, 𝟙 a.S, e.hom, ?_⟩
      show a.x = e.hom ≫ xK
      simp only [xK, ← Category.assoc, e.hom_inv_id, Category.id_comp]
    have hsp : Points.mk (F := yoneda.obj A)
          ⟨Spec (CommRingCat.of K),
            IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField (K : Type u)),
            xK⟩ = schemePoint A (xK (IsLocalRing.closedPoint (K : Type u))) :=
      points_mk_spec_eq_schemePoint xK
    exact ⟨xK (IsLocalRing.closedPoint (K : Type u)), (hmk.trans hsp).symm⟩

/-- A family of elements generating the unit ideal has basic opens covering the scheme. -/
theorem exists_mem_basicOpen_of_span_eq_top {A : Scheme.{u}} {ι : Type*} (r : ι → Γ(A, ⊤))
    (hspan : Ideal.span (Set.range r) = ⊤) (x : A) : ∃ i, x ∈ A.basicOpen (r i) := by
  have hcov : (⨆ i ∈ Set.range r, A.basicOpen i) = ⊤ := iSup_basicOpen_of_span_eq_top ⊤ _ hspan
  have hx : x ∈ (⨆ i ∈ Set.range r, A.basicOpen i) := by
    rw [hcov]
    exact TopologicalSpace.Opens.mem_top x
  rw [TopologicalSpace.Opens.mem_iSup] at hx
  obtain ⟨i, hx⟩ := hx
  rw [TopologicalSpace.Opens.mem_iSup] at hx
  obtain ⟨hi, hx⟩ := hx
  obtain ⟨j, rfl⟩ := hi
  exact ⟨j, hx⟩

end HodgeAtoms.Stack
