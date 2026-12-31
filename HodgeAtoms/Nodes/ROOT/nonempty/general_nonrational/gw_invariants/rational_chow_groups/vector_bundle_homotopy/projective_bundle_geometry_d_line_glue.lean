module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_core
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_taut_compat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_line.line_at_point
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_line_by_mono
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_line_comparison

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A line comparison at a point is one at any equal point. -/
theorem line_exists_congr {Z : StackInGroupoids.{u}} (L M : StackFiniteLocallyFreeModule Z)
    (inc : L.carrier ⟶ M.carrier) {T : Scheme.{u}} {z z₀ : Z.toSchPseudofunctor.obj ⟨op T⟩}
    (hz : z = z₀) {A : FiniteLocallyFreeSheaf T} (j : A ⟶ M.pullback ⟨T, z₀⟩)
    (H : ∃ e : L.pullback ⟨T, z₀⟩ ≅ A,
      e.hom ≫ j = stackFiniteLocallyFree_pullbackHom inc ⟨T, z₀⟩)
    (h : M.pullback ⟨T, z⟩ = M.pullback ⟨T, z₀⟩) :
    ∃ e : L.pullback ⟨T, z⟩ ≅ A,
      e.hom ≫ j = stackFiniteLocallyFree_pullbackHom inc ⟨T, z⟩ ≫ eqToHom h := by
  subst hz
  obtain ⟨e, he⟩ := H
  exact ⟨e, by rw [eqToHom_refl, Category.comp_id]; exact he⟩

/-- Pointwise line comparisons over a base-change square glue to one of modules. -/
theorem exists_line_of_pointwise {W Z Y Q : StackInGroupoids.{u}} (g : W ⟶ Z) (p : Z ⟶ Y)
    (q : W ⟶ Q) (v : Q ⟶ Y) (h : g ≫ p = q ≫ v) (F : StackFiniteLocallyFreeModule Y)
    (M : StackFiniteLocallyFreeModule Z)
    (inc : M.carrier ⟶ (stackFiniteLocallyFree_pullback p F).carrier)
    (N : StackFiniteLocallyFreeModule W)
    (tgt : N.carrier ⟶ (stackFiniteLocallyFree_pullback q
      (stackFiniteLocallyFree_pullback v F)).carrier)
    (hj : ∀ y, Mono (stackFiniteLocallyFree_pullbackHom tgt y))
    (H : ∀ y, ∃ e : (stackFiniteLocallyFree_pullback g M).pullback y ≅ N.pullback y,
      e.hom ≫ stackFiniteLocallyFree_pullbackHom tgt y =
        stackFiniteLocallyFree_pullbackHom inc ((Pseudofunctor.CoGrothendieck.map g).obj y) ≫
          eqToHom (congrArg (fun m => (stackFiniteLocallyFree_pullback m F).pullback y) h)) :
    ∃ e : (stackFiniteLocallyFree_pullback g M).carrier ≅ N.carrier,
      e.inv ≫ stackFiniteLocallyFree_pullbackMap g inc ≫
        (stackFiniteLocallyFree_pullbackCompIso g p F).hom ≫
        eqToHom (congrArg (fun m => (stackFiniteLocallyFree_pullback m F).carrier) h) ≫
        (stackFiniteLocallyFree_pullbackCompIso q v F).inv = tgt := by
  choose e he using H
  exact exists_carrierIso_of_mono (L := stackFiniteLocallyFree_pullback g M) (L' := N)
    (V := stackFiniteLocallyFree_pullback q (stackFiniteLocallyFree_pullback v F)) _ tgt hj e
    (fun y => (he y).trans (pullbackHom_comparison g p q v h F M inc y).symm)

/-- Pointwise line comparisons over the same stack glue to one of modules. -/
theorem exists_line_of_pointwise_same {W Z Y : StackInGroupoids.{u}} (g : W ⟶ Z) (p : Z ⟶ Y)
    (q : W ⟶ Y) (h : g ≫ p = q) (F : StackFiniteLocallyFreeModule Y)
    (M : StackFiniteLocallyFreeModule Z)
    (inc : M.carrier ⟶ (stackFiniteLocallyFree_pullback p F).carrier)
    (N : StackFiniteLocallyFreeModule W)
    (tgt : N.carrier ⟶ (stackFiniteLocallyFree_pullback q F).carrier)
    (hj : ∀ y, Mono (stackFiniteLocallyFree_pullbackHom tgt y))
    (H : ∀ y, ∃ e : (stackFiniteLocallyFree_pullback g M).pullback y ≅ N.pullback y,
      e.hom ≫ stackFiniteLocallyFree_pullbackHom tgt y =
        stackFiniteLocallyFree_pullbackHom inc ((Pseudofunctor.CoGrothendieck.map g).obj y) ≫
          eqToHom (congrArg (fun m => (stackFiniteLocallyFree_pullback m F).pullback y) h)) :
    ∃ e : (stackFiniteLocallyFree_pullback g M).carrier ≅ N.carrier,
      e.inv ≫ stackFiniteLocallyFree_pullbackMap g inc ≫
        (stackFiniteLocallyFree_pullbackCompIso g p F).hom ≫
        eqToHom (congrArg (fun m => (stackFiniteLocallyFree_pullback m F).carrier) h) = tgt := by
  choose e he using H
  exact exists_carrierIso_of_mono (L := stackFiniteLocallyFree_pullback g M) (L' := N)
    (V := stackFiniteLocallyFree_pullback q F) _ tgt hj e
    (fun y => (he y).trans (pullbackHom_comparison_same g p q h F M inc y).symm)

end HodgeAtoms.Stack
