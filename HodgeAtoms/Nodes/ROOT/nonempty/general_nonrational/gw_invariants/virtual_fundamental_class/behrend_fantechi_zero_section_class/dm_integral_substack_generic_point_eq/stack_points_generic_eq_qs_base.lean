module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_lift_generization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_fibre_specializes
public import Mathlib.Topology.Sober
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Generic points of a separated finite type Deligne–Mumford stack over any base scheme
are unique. -/
@[blueprint "dm_integral_substack_generic_point_eq.stack_points_generic_eq_qs_base"]
theorem stackPoints_generic_eq_qs_base {B : Scheme.{u}}
    (X : StackOver B)
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (ξ η : StackPoints X.X)
    (hξ : IsGenericPoint ξ Set.univ) (hη : IsGenericPoint η Set.univ) : ξ = η := by
  have hcl : closure ({ξ} : Set (StackPoints X.X)) = closure {η} :=
    inseparable_iff_closure_eq.mp (hξ.inseparable hη)
  obtain ⟨U, t, he, hs⟩ := hX.1.exists_etale_atlas
  have hsmooth : IsRepresentableWith (HoldsViaSome @Smooth) t := by
    refine ⟨he.1, he.2.1, fun T a => ?_⟩
    obtain ⟨R, π, hπ⟩ := he.2.2 T a
    exact ⟨R, π, by have := hπ; infer_instance⟩
  have hsurj : Function.Surjective (StackPoints.ofScheme t) :=
    smoothAtlas_pointOfScheme_surjective X.X ⟨U, t, hsmooth, hs⟩
  obtain ⟨u, hu⟩ := hsurj ξ
  have hηξ : η ⤳ StackPoints.ofScheme t u := by
    rw [hu, specializes_iff_mem_closure, ← hcl]
    exact subset_closure rfl
  obtain ⟨v, hvu, hv⟩ := etaleAtlas_lift_generization X hX t he hs u η hηξ
  have hξη : ξ ⤳ StackPoints.ofScheme t v := by
    rw [hv, specializes_iff_mem_closure, hcl]
    exact subset_closure rfl
  obtain ⟨w, hwv, hw⟩ := etaleAtlas_lift_generization X hX t he hs v ξ hξη
  have hwu : w = u :=
    etaleAtlas_eq_of_specializes_of_map_eq X hX t he w u
      (hwv.trans hvu) (hw.trans hu.symm)
  have hwv' : u ⤳ v := hwu ▸ hwv
  have hvu_eq : v = u := (hvu.antisymm hwv').eq
  exact (hv.symm.trans ((congrArg (StackPoints.ofScheme t) hvu_eq).trans hu)).symm

end HodgeAtoms.Stack
