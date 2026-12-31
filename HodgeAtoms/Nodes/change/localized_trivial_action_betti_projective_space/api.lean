module

public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_space
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_hyperplane_twisting_sheaf
import all HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_space
import all HodgeAtoms.Nodes.def.chow.equivariant_chern_operations_compatible.scheme_maps_module
import all HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_ofTrans

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- At the identity test point of the scheme stack of `P^n`, the module `O(1)` pulled back to the
stack has underlying sheaf isomorphic to `O(1)` on `P^n`. -/
theorem stackProjSpaceO1_pullback_identity_iso {K : Type} [Field K] (n : ℕ) :
    let U := AlgebraicGeometry.ProjectiveSpace n K
    let pt : (schemeStack U).toSchPseudofunctor.CoGrothendieck := ⟨U, ⟨⟨𝟙 U⟩⟩⟩
    Nonempty (((stackProjSpaceO1 K n).pullback pt).obj ≅ (projSpaceO1 K n).obj) := by
  classical
  let U := AlgebraicGeometry.ProjectiveSpace n K
  let pt : (schemeStack U).toSchPseudofunctor.CoGrothendieck := ⟨U, ⟨⟨𝟙 U⟩⟩⟩
  change Nonempty (((stackProjSpaceO1 K n).pullback pt).obj ≅ (projSpaceO1 K n).obj)
  dsimp only [stackProjSpaceO1, stackFiniteLocallyFree_ofSchemeMaps,
    stackFiniteLocallyFree_ofTrans, projStackStructureMaps]
  change Nonempty (((FiniteLocallyFreeSheaf.pullback (projStackStructureMaps K n pt)).obj
    (projSpaceO1FLF K n)).obj ≅ (projSpaceO1 K n).obj)
  have hc : projStackStructureMaps K n pt = 𝟙 U := rfl
  rw [hc]
  refine ⟨(ObjectProperty.ι _).mapIso
    ((FiniteLocallyFreeSheaf.pullbackId U).app (projSpaceO1FLF K n)) ≪≫ Iso.refl _⟩

/-- The stack module `O(1)` on the scheme stack of `P^n` has rank one at every test point. -/
theorem stackProjSpaceO1_rank {K : Type} [Field K] (n : ℕ)
    (x : (schemeStack (AlgebraicGeometry.ProjectiveSpace n K)).toSchPseudofunctor.CoGrothendieck)
    (t : x.base) :
    ((stackProjSpaceO1 K n).pullback x).rank t = 1 := by
  classical
  dsimp only [stackProjSpaceO1, stackFiniteLocallyFree_ofSchemeMaps,
    stackFiniteLocallyFree_ofTrans, projStackStructureMaps]
  rw [FiniteLocallyFreeSheaf.rank_pullback_apply]
  exact TauCeti.AlgebraicGeometry.InvertibleSheaf.rank_toFiniteLocallyFree_apply _ _

/-- The family of maps from test points of the scheme stack `P^n` to `P^n` is the tautological
map of the test point. -/
theorem projStackStructureMaps_apply (K : Type) [CommRing K] (n : ℕ)
    (y : (schemeStack (AlgebraicGeometry.ProjectiveSpace n K)).toSchPseudofunctor.CoGrothendieck) :
    projStackStructureMaps K n y = y.fiber.down.as := by
  rfl

/-- The twisting sheaf `O(1)` on the scheme stack `P^n` is the module built from the compatible
tautological family of scheme maps into `P^n`. -/
theorem stackProjSpaceO1_eq_ofSchemeMaps (K : Type) [Field K] (n : ℕ) :
    stackProjSpaceO1 K n =
      stackFiniteLocallyFree_ofSchemeMaps (projSpaceO1FLF K n)
        (projStackStructureMaps K n) (projStackStructureMaps_natural K n) := by
  rfl

/-- Pulling back `O(1)` on `P^(n+1)` along Oka's hyperplane gives `O(1)` on `P^n` as finite
locally free sheaves. -/
theorem projSpaceO1FLF_hyperplane_pullback_iso {K : Type} [Field K] (n : ℕ) :
    Nonempty ((FiniteLocallyFreeSheaf.pullback
        (AlgebraicGeometry.ProjectiveSpace.hyperplane n K)).obj (projSpaceO1FLF K (n + 1)) ≅
      projSpaceO1FLF K n) := by
  obtain ⟨e0⟩ := HodgeAtoms.hyperplaneGradedHom_pullbackTwistingSheaf_iso n K 1
  refine ⟨ObjectProperty.isoMk
    (Scheme.Modules.isFiniteLocallyFree (AlgebraicGeometry.ProjectiveSpace n K)) ?_⟩
  refine (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj
    (AlgebraicGeometry.ProjectiveSpace.hyperplane n K) (projSpaceO1FLF K (n + 1)))) ≪≫ ?_
  exact e0

end HodgeAtoms.Stack
