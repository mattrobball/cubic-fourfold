module

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialDegreePullbackFunctor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_etale_augmentation_square_chart_compat.degreePullbackAdjunction_sectionPairs

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.SimplicialSpaceEtaleSite

universe u

set_option backward.isDefEq.respectTransparency false in
/-- On a level the direct image is restriction along base change. The
adjoint of the structure map pulls functions back by the second projection. -/
theorem degreePullbackAdjunction
    {D E : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (b : D ⟶ E)
    (j : SemiSimplexCategoryᵒᵖ) :
    let KD := etaleTopology (ofAlgSpace (D.obj j)).toSchPseudofunctor
    let KE := etaleTopology (ofAlgSpace (E.obj j)).toSchPseudofunctor
    let P := degreePullbackFunctor b j
    let l := inducedEtaleRingedToposMorphism (ofPresheafHom (b.app j).hom)
      (algebraicSpace_isDeligneMumford (E.obj j)) (algebraicSpace_isDeligneMumford (D.obj j))
    ∃ (_ : P.IsContinuous KE KD),
      ∃ adj : l.geometric.L ⊣ P.sheafPushforwardContinuous (Type (u + 1)) KE KD,
        ∀ V, ∃ π : (P.obj V).V ⟶ V.V,
          HEq π.hom (CategoryTheory.Limits.pullback.snd (b.app j).hom
            ((degreeInclusion E j).obj V).obj.hom.hom) ∧
          ∀ s : globalFunctions V.V.obj,
            ((adj.homEquiv _ _ ((sheafCompose KD (forget CommRingCat.{u + 1})).map
              l.structureMap)).hom.app (op V))
                ((toSheafify KE (HodgeAtoms.Stack.structurePresheaf
                  (ofAlgSpace (E.obj j)).toSchPseudofunctor)).app (op V) s) =
            (toSheafify KD (HodgeAtoms.Stack.structurePresheaf
              (ofAlgSpace (D.obj j)).toSchPseudofunctor)).app (op (P.obj V))
                (globalFunctionsMap π.hom s) := by
  intro KD KE P l
  obtain ⟨cont, adj, h⟩ := degreePullbackAdjunction_sectionPairs b j
  refine ⟨cont, adj, fun V => ?_⟩
  obtain ⟨q, hq, hring, -, -⟩ := h V
  exact ⟨q.1, hq, hring⟩

end HodgeAtoms.Stack.SimplicialSpaceEtaleSite
