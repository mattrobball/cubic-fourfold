module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Restrict

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace HodgeAtoms

universe u

/-- The local ring of an open subscheme at a point maps to the local ring of the scheme, sending
the germ of a restricted function to its germ. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.open_stalk_retraction"]
theorem exists_open_stalk_retraction {Z : Scheme.{u}} (W : Z.Opens) (x : W) :
    ∃ χ : W.toScheme.presheaf.stalk x →+* Z.presheaf.stalk (x : Z),
      ∀ (U : Z.Opens) (V : W.toScheme.Opens) (h : V ≤ W.ι ⁻¹ᵁ U) (hV : x ∈ V) (a : Γ(Z, U)),
        χ (W.toScheme.presheaf.germ V x hV (W.ι.appLE U V h a)) =
          Z.presheaf.germ U (x : Z) (h hV) a := by
  refine ⟨(W.stalkIso x).hom.hom, fun U V h hV a => ?_⟩
  have h₁ : W.toScheme.presheaf.germ V x hV (W.ι.appLE U V h a) =
      W.ι.stalkMap x (Z.presheaf.germ U (x : Z) (h hV) a) := by
    rw [Scheme.Hom.appLE, ConcreteCategory.comp_apply]
    exact (TopCat.Presheaf.germ_res_apply W.toScheme.presheaf (homOfLE h) x hV _).trans
      (Scheme.Hom.germ_stalkMap_apply W.ι U x (h hV) a).symm
  rw [h₁, ← Scheme.Opens.stalkIso_inv]
  exact Iso.inv_hom_id_apply (W.stalkIso x) _

end HodgeAtoms
