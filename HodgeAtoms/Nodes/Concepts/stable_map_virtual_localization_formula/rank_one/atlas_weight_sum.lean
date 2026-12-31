module

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.weight_sum_iso
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.atlas_map_descent
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_pullback_map_id
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pullback_exact

/-! # Detecting a direct sum presentation on the quotient atlas -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- If inclusions and projections of a splitting on the atlas descend, they give a direct
sum presentation on the quotient. -/
theorem exists_iso_of_atlas_splitting {F Q : StackInGroupoids.{0}} (t : StackInGroupoids.Hom F Q)
    (cover : ∀ x : Q.toSchPseudofunctor.CoGrothendieck,
      ∃ (y : F.toSchPseudofunctor.CoGrothendieck)
        (f : (Pseudofunctor.CoGrothendieck.map t).obj y ⟶ x),
        Flat f.base ∧ LocallyOfFinitePresentation f.base ∧ Surjective f.base)
    (B z : StackFiniteLocallyFreeModule Q) (hz : IsZero z.carrier)
    {ι : Type*} (l : List ι) (hl : l.Nodup) (K : ι → StackFiniteLocallyFreeModule Q)
    (s : ∀ i, Retract (stackFiniteLocallyFree_pullback t (K i)).carrier
      (stackFiniteLocallyFree_pullback t B).carrier)
    (ho : ∀ i j, i ≠ j → (s i).i ≫ (s j).r = 0)
    (hs : (l.map fun i => (s i).r ≫ (s i).i).sum = 𝟙 _)
    (lift : ∀ i, ∃ (u : B.carrier ⟶ (K i).carrier) (v : (K i).carrier ⟶ B.carrier),
      stackFiniteLocallyFree_pullbackMap t u = (s i).r ∧
      stackFiniteLocallyFree_pullbackMap t v = (s i).i) :
    Nonempty (B.carrier ≅ ((l.map K).foldr stackFiniteLocallyFree_biprod z).carrier) := by
  choose u v hu hv using lift
  refine exists_foldr_biprod_iso B z hz l hl K u v (fun i => ?_) (fun i j h => ?_) ?_
  · apply carrierMap_ext_of_atlas t cover
    rw [stackFiniteLocallyFree_pullbackMap_comp, hv, hu, (s i).retract,
      stackFiniteLocallyFree_pullbackMap_id]
  · apply carrierMap_ext_of_atlas t cover
    rw [stackFiniteLocallyFree_pullbackMap_comp, hv, hu, ho i j h,
      stackFiniteLocallyFree_pullbackMap_zero]
  · apply carrierMap_ext_of_atlas t cover
    let Φ : (B.carrier ⟶ B.carrier) →+
        ((stackFiniteLocallyFree_pullback t B).carrier ⟶
          (stackFiniteLocallyFree_pullback t B).carrier) :=
      { toFun := stackFiniteLocallyFree_pullbackMap t
        map_zero' := stackFiniteLocallyFree_pullbackMap_zero t
        map_add' := by
          intro a b
          apply SheafOfModules.hom_ext
          rw [SheafOfModules.add_val, stackFiniteLocallyFree_pullbackMap_val,
            stackFiniteLocallyFree_pullbackMap_val, stackFiniteLocallyFree_pullbackMap_val,
            SheafOfModules.add_val]
          rfl }
    rw [stackFiniteLocallyFree_pullbackMap_id, ← hs]
    refine (map_list_sum Φ _).trans ?_
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
    change stackFiniteLocallyFree_pullbackMap t (u i ≫ v i) = _
    rw [stackFiniteLocallyFree_pullbackMap_comp, hu, hv]

end HodgeAtoms.Stack
