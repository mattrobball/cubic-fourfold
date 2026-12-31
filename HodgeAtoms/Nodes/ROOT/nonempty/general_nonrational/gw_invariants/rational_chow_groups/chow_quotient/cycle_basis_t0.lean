module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_fibre_specializes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_lift_generization
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The point space of a Deligne–Mumford stack of finite type is T0: closure
determines the point. -/
@[blueprint "stack_rational_cycle_basis_comparison_t0"]
theorem rationalCycleBasisT0 {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (_hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (ξ η : StackPoints X.X) :
    closure {η} = closure {ξ} → η = ξ := by
  intro hcl
  obtain ⟨U, t, he, hs⟩ := _hX.1.exists_etale_atlas
  have hsmooth : IsRepresentableWith (HoldsViaSome @Smooth) t :=
    ⟨he.1, he.2.1, fun T a => (he.2.2 T a).imp fun R hR => hR.imp fun π hπ => by
      have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
      infer_instance⟩
  have hsurj : Function.Surjective (StackPoints.ofScheme t) :=
    smoothAtlas_pointOfScheme_surjective X.X ⟨U, t, hsmooth, hs⟩
  obtain ⟨u, hu⟩ := hsurj ξ
  have hηξ : η ⤳ StackPoints.ofScheme t u := by
    rw [hu, specializes_iff_mem_closure, hcl]
    exact subset_closure rfl
  obtain ⟨v, hvu, hv⟩ := etaleAtlas_lift_generization X _hX t he hs u η hηξ
  have hξη : ξ ⤳ StackPoints.ofScheme t v := by
    rw [hv, specializes_iff_mem_closure, ← hcl]
    exact subset_closure rfl
  obtain ⟨w, hwv, hw⟩ := etaleAtlas_lift_generization X _hX t he hs v ξ hξη
  have hwu : w = u :=
    etaleAtlas_eq_of_specializes_of_map_eq X _hX t he w u (hwv.trans hvu) (hw.trans hu.symm)
  subst hwu
  have hvu_eq : v = w := (hvu.antisymm hwv).eq
  exact hv.symm.trans ((congrArg (StackPoints.ofScheme t) hvu_eq).trans hu)

end HodgeAtoms.Stack
