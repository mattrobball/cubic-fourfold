module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c_pullback_map_helpers.stack_finite_locally_free_carrier_iso_of_pullback_iso

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open MonoidalCategory
namespace HodgeAtoms
universe u

/-- The associator on test schemes descends to the carriers of Cartesian bundles. -/
theorem bigJFixed_tensor_assoc {X : StackInGroupoids.{u}}
    (A B C : StackFiniteLocallyFreeModule X) :
    Nonempty ((stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_tensor A B) C).carrier ≅
      (stackFiniteLocallyFree_tensor A (stackFiniteLocallyFree_tensor B C)).carrier) := by
  have aux {T W : Scheme.{u}} (g : T ⟶ W) (a b c : FiniteLocallyFreeSheaf W)
      {a' b' c' : FiniteLocallyFreeSheaf T}
      (x : (FiniteLocallyFreeSheaf.pullback g).obj a ≅ a')
      (y : (FiniteLocallyFreeSheaf.pullback g).obj b ≅ b')
      (z : (FiniteLocallyFreeSheaf.pullback g).obj c ≅ c') :
      (FiniteLocallyFreeSheaf.pullback g).mapIso (α_ a b c) ≪≫
        stackProjectiveBundlePullbackTensorIso g a (b ⊗ c) ≪≫
        (x ⊗ᵢ (stackProjectiveBundlePullbackTensorIso g b c ≪≫ (y ⊗ᵢ z))) =
      (stackProjectiveBundlePullbackTensorIso g (a ⊗ b) c ≪≫
        ((stackProjectiveBundlePullbackTensorIso g a b ≪≫ (x ⊗ᵢ y)) ⊗ᵢ z)) ≪≫
          (α_ a' b' c') := by
    apply Iso.ext
    simp only [stackProjectiveBundlePullbackTensorIso_eq_μIso, Iso.trans_hom,
      Functor.mapIso_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv, tensorIso_hom, Category.assoc]
    have h := Functor.OplaxMonoidal.associativity_assoc (FiniteLocallyFreeSheaf.pullback g)
      a b c (x.hom ⊗ₘ (y.hom ⊗ₘ z.hom))
    rw [← associator_naturality] at h
    simpa only [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom, Category.id_comp] using h.symm
  obtain ⟨e,-⟩ := stackFiniteLocallyFree_carrierIso_of_pullbackIso
    (M₀ := stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_tensor A B) C)
    (M₁ := stackFiniteLocallyFree_tensor A (stackFiniteLocallyFree_tensor B C))
    (fun v => α_ (A.pullback v) (B.pullback v) (C.pullback v)) (by
      intro w v f
      simp only [stackFiniteLocallyFree_trans_tensor]
      exact aux f.base _ _ _ (stackFiniteLocallyFree_trans A f)
        (stackFiniteLocallyFree_trans B f) (stackFiniteLocallyFree_trans C f))
  exact ⟨e⟩
end HodgeAtoms
