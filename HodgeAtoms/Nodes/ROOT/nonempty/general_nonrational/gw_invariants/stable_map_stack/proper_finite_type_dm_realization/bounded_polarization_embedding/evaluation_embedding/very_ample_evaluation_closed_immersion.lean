module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.very_ample_line_bundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.RingTheory.Ideal.AssociatedGraded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.invertible_sheaf_projective_bundle_pi_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.very_ample_evaluation_closed_immersion.evaluation_epi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.very_ample_evaluation_closed_immersion.comparison

public section

universe u

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- If a basis of all global sections of an invertible sheaf `L` on a quasi-compact,
quasi-separated `K`-scheme `X` gives a closed immersion into projective space, then evaluation is
an epimorphism, `P_X(L) ≅ X`, and the induced morphism to `P_K(p_* L)` is a closed immersion. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.very_ample_evaluation_closed_immersion"]
theorem isVeryAmple_evaluation_closedImmersion
    {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [QuasiCompact (X ↘ Spec (.of K))] [QuasiSeparated (X ↘ Spec (.of K))]
    (L : InvertibleSheaf X) (hL : IsVeryAmple K X L) :
    let p := X ↘ Spec (.of K)
    let E := (Scheme.Modules.pushforward p).obj L.obj
    let ev := (Scheme.Modules.pullbackPushforwardAdjunction p).counit.app L.obj
    letI : L.obj.IsQuasicoherent := inferInstance
    letI : E.IsQuasicoherent := inferInstance
    ∃ (hEv : Epi ev) (hIso : IsIso L.obj.projectiveBundleπ),
      letI := hEv
      letI := hIso
      IsClosedImmersion
        (inv L.obj.projectiveBundleπ ≫ Scheme.Modules.projectiveBundleMap p E L.obj ev) := by
  have hEv : Epi
      ((Scheme.Modules.pullbackPushforwardAdjunction (X ↘ Spec (.of K))).counit.app L.obj) :=
    veryAmple_evaluation_epi L hL
  have hIso : IsIso L.obj.projectiveBundleπ := invertibleSheaf_projectiveBundleπ_isIso L
  refine ⟨hEv, hIso, ?_⟩
  exact veryAmple_evaluation_isClosedImmersion L hL hEv

end HodgeAtoms
