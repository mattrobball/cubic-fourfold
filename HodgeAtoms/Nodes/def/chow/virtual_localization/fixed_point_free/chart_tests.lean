module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.cartesian_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.etale_tests
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.etale_local_atlas_lift
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Over a specified subset of stack points it suffices to test finite surjectivity
of a represented pullback on schemes mapping through a smooth atlas. -/
theorem finite_surjective_of_cartesian_tests {Q B : StackInGroupoids.{u}} {U T Z : Scheme.{u}}
    (c : StackInGroupoids.Hom (schemeStack U) Q)
    (hs : IsRepresentableWith (HoldsViaSome @Smooth) c)
    (he : IsRepresentableWith (HoldsViaSome @Surjective) c)
    (b : StackInGroupoids.Hom B Q) (E : Set (StackPoints Q))
    (tests : ∀ (D : Scheme.{u}) (d : D ⟶ U), (∀ z, StackPoints.ofScheme c (d z) ∈ E) →
      ∃ (Y : Scheme.{u}) (f : Y ⟶ D) (g : StackInGroupoids.Hom (schemeStack Y) B),
        IsFinite f ∧ Surjective f ∧
        IsTwoCartesian (schemeStackMap f) g ((schemeStackMap d).vcomp c) b)
    (t : StackInGroupoids.Hom (schemeStack T) Q) (ht : ∀ z, StackPoints.ofScheme t z ∈ E)
    (f : Z ⟶ T) (g : StackInGroupoids.Hom (schemeStack Z) B)
    (sq : IsTwoCartesian (schemeStackMap f) g t b) : IsFinite f ∧ Surjective f := by
  let A : SmoothAtlas Q.toSchPseudofunctor := ⟨U, c, hs, he⟩
  obtain ⟨W, q, s, het, hsur, _, _, hcomp⟩ := SmoothAtlas.etaleLocalAtlasLiftEta Q A t
  apply finite_surjective_of_etale_tests f W q het hsur
  intro x
  obtain ⟨e⟩ := hcomp x
  have hx (z : W x) : StackPoints.ofScheme c (s x z) ∈ E := by
    have eq : StackPoints.ofScheme c (s x z) = StackPoints.ofScheme t (q x z) :=
      (StackPoints.ofScheme_precomp c (s x) z).symm.trans
        ((StackPoints.ofScheme_eq_of_modification e.hom.as z).trans
          (StackPoints.ofScheme_precomp t (q x) z))
    exact eq.symm ▸ ht (q x z)
  obtain ⟨Y, l, a, hl, ha, hcart⟩ := tests _ (s x) hx
  have h := isTwoCartesian_paste_left (isTwoCartesian_swap sq)
    (schemePullbackIsTwoCartesian (IsPullback.of_hasPullback f (q x))) rfl rfl
  exact finite_surjective_of_cartesian_comparison (isTwoCartesian_swap h)
    (isTwoCartesian_swap (isTwoCartesian_of_iso_bottom e (isTwoCartesian_swap hcart))) hl ha

end HodgeAtoms.Stack
