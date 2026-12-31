module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.dual_tensor_epi
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.dual_precomp
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.dual_terms_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_hom_obstruction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_closed_immersion_criterion_dual_cohomology

public section

open CategoryTheory Limits Pretriangulated MonoidalCategory MonoidalClosed

namespace HodgeAtoms.Stack

/-- For a triangle A to X to Y, the first cohomology of the dual of F(A)
vanishes if tensor by A preserves positive degrees and the duals of Y
and its transported inverse shift satisfy the indicated bounds. -/
theorem dualPullbackTensorVanishing
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    [MonoidalCategory (DerivedCategory C)] [BraidedCategory (DerivedCategory C)]
    [MonoidalClosed (DerivedCategory C)]
    [MonoidalCategory (DerivedCategory D)] [BraidedCategory (DerivedCategory D)]
    [MonoidalClosed (DerivedCategory D)]
    (F : DerivedCategory C ⥤ DerivedCategory D) [F.Monoidal] [F.CommShift ℤ] [F.IsTriangulated]
    (hF : ∀ K : DerivedCategory C, K.IsLE 0 → (F.obj K).IsLE 0)
    (hU : (𝟙_ (DerivedCategory C)).IsLE 0)
    (hT : ∀ N : DerivedCategory C, ∃ _ : (tensorRight N).CommShift ℤ, (tensorRight N).IsTriangulated)
    {A X Y X' Y' : DerivedCategory C} [ExactPairing X' X] [ExactPairing Y' Y]
    (u : A ⟶ X) (x : X ⟶ Y) (w : Y ⟶ A⟦(1 : ℤ)⟧)
    (ht : Triangle.mk u x w ∈ distTriang _)
    (hA : ∀ N : DerivedCategory C, N.IsGE 1 → (A ⊗ N).IsGE 1)
    (hY : ((ihom Y).obj (𝟙_ _)).IsLE 1)
    (hz : IsZero ((DerivedCategory.homologyFunctor D 1).obj
      ((ihom (F.obj (Y⟦(-1 : ℤ)⟧))).obj (𝟙_ _)))) :
    IsZero ((DerivedCategory.homologyFunctor D 1).obj
      ((ihom (F.obj A)).obj (𝟙_ _))) := by
  let H := DerivedCategory.homologyFunctor D 1
  let dual := (internalHom.flip).obj (𝟙_ (DerivedCategory D))
  have hx := dualTensor_homologyEpi (X' := X') (Y' := Y') F hF hU hT u x w ht hA hY
  have : IsIso (monoidalInternalDualComparison F X) :=
    monoidalInternalDualComparison_isIso F X X'
  have epi : Epi (H.map (dual.map (F.map x).op)) := by
    have comp : Epi (H.map (monoidalInternalDualComparison F Y) ≫
        H.map ((pre (F.map x)).app (𝟙_ _))) := by
      rw [← H.map_comp, monoidalInternalDualComparison_naturality, H.map_comp]
      exact epi_comp _ _
    exact epi_of_epi (H.map (monoidalInternalDualComparison F Y)) (H.map ((pre (F.map x)).app (𝟙_ _)))
  obtain ⟨e, he⟩ := exists_dualHom_equiv (D := DerivedCategory D)
  obtain ⟨z, -⟩ := dualHom_homology_exact dual e he _ (F.map_distinguished _ ht) 1
  have hu : H.map (dual.map (F.map u).op) = 0 := by
    rw [← cancel_epi (H.map (dual.map (F.map x).op)), comp_zero]
    exact z
  obtain ⟨_, ex⟩ := dualHom_homology_exact dual e he _
    (F.map_distinguished _ (inv_rot_of_distTriang _ ht)) 1
  have ep : Epi (H.map (dual.map (F.map u).op)) := ex.epi_f (hz.eq_of_tgt _ _)
  change IsZero (H.obj (dual.obj (Opposite.op (F.obj A))))
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (cancel_epi (H.map (dual.map (F.map u).op))).mp
  rw [comp_zero, Category.comp_id]
  exact hu

end HodgeAtoms.Stack
