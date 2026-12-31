module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_every_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_sep.comp_space
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.space_rep_transport_second
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.SourceDescent
import TauCeti.CategoryTheory.MorphismProperty.Representable.Basic
import Mathlib.CategoryTheory.MorphismProperty.Representable

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.mark_smooth_collision
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.IsAlgClosed.Basic

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Restricting a smooth chart along an étale map preserves its relative dimension. -/
@[blueprint "HodgeAtoms.Stack.insertion_open"]
theorem insertion_open {A B C : SchPseudofunctor.{u}} (m : ℕ)
    (f : A.StrongTrans B) (g : B.StrongTrans C)
    (hf : IsRepresentableWith (HoldsViaSome @Etale) f)
    (hg : IsRepresentableWith (HoldsViaSome (@SmoothOfRelativeDimension m)) g) :
    IsRepresentableWith (HoldsViaSome (@SmoothOfRelativeDimension m)) (f.vcomp g) := by
  refine ⟨hf.1, hg.2.1, fun T t => ?_⟩
  obtain ⟨R,hR⟩ := hg.2.2 T t
  obtain ⟨Q,φ,hφ,hbase⟩ := spaceRep_vcomp_of_representable f g t hf R
  obtain ⟨π,hπ⟩ := (holdsViaSome_iff_exists _).mp hR
  obtain ⟨W,k,q,hpb,hq⟩ := hbase _ π.a
  obtain ⟨ρ,hρ⟩ := (holdsViaSome_iff_exists q).mp hq
  have hcomp : EtaleAtlas (ρ.a ≫ k) := by
    constructor
    · have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
        MorphismProperty.IsMultiplicative.toIsStableUnderComposition
      have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderComposition :=
        MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Etale.{u})
      exact MorphismProperty.comp_mem _ _ _ ρ.isEtaleAtlas.etale
        ((MorphismProperty.relative_isStableUnderBaseChange (P := @Etale) (F := yoneda)).of_isPullback
          hpb.flip π.isEtaleAtlas.etale)
    · have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
        MorphismProperty.IsMultiplicative.toIsStableUnderComposition
      have : (MorphismProperty.presheaf @Surjective.{u}).IsStableUnderComposition :=
        MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Surjective.{u})
      exact MorphismProperty.comp_mem _ _ _ ρ.isEtaleAtlas.surjective
        ((MorphismProperty.relative_isStableUnderBaseChange (P := @Surjective) (F := yoneda)).of_isPullback
          hpb.flip π.isEtaleAtlas.surjective)
  refine ⟨Q, (holdsViaSome_iff_exists _).mpr ⟨⟨_,_,hcomp⟩, ?_⟩⟩
  have he : yoneda.preimage ((ρ.a ≫ k) ≫ Q.toBase) =
      yoneda.preimage (ρ.a ≫ q) ≫ yoneda.preimage (π.a ≫ R.toBase) := by
    apply yoneda.map_injective
    rw [yoneda.map_comp, yoneda.map_preimage, yoneda.map_preimage, yoneda.map_preimage, hφ,
      Category.assoc, ← Category.assoc k, hpb.w, Category.assoc, Category.assoc]
  have := (Etale.iff_smoothOfRelativeDimension_zero _).mp hρ
  have h : SmoothOfRelativeDimension m (yoneda.preimage (π.a ≫ R.toBase)) := hπ
  have hd : SmoothOfRelativeDimension (0 + m)
      (yoneda.preimage (ρ.a ≫ q) ≫ yoneda.preimage (π.a ≫ R.toBase)) := by infer_instance
  rw [Nat.zero_add, ← he] at hd
  exact hd

end HodgeAtoms.Stack
