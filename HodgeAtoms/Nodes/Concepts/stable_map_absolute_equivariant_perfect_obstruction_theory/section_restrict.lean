module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.homotopy_reindex_counit_cells
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.simplicial_space_etale_site_reindex.api
import TauCeti.CategoryTheory.Adjunction.Mates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.identity
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.section_value
public noncomputable section

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

open SimplicialSpaceEtaleSite

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

theorem reindexSection_common_refinement
    {D B : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (j : D ⟶ B)
    {U : SimplicialSpaceEtaleSite D} {P Q : SimplicialSpaceEtaleSite B}
    (r : U ⟶ (pullbackFunctor j).obj P) (s : U ⟶ (pullbackFunctor j).obj Q) :
    ∃ (W : SimplicialSpaceEtaleSite B) (a : U ⟶ (pullbackFunctor j).obj W)
      (p : W ⟶ P) (q : W ⟶ Q),
      a ≫ (pullbackFunctor j).map p = r ∧ a ≫ (pullbackFunctor j).map q = s := by
  let F := pullbackFunctor j
  have : IsCofiltered (StructuredArrow U F) :=
    (pullbackFunctor_isSiteMorphism j).2.cofiltered U
  let R : StructuredArrow U F := StructuredArrow.mk r
  let S : StructuredArrow U F := StructuredArrow.mk s
  obtain ⟨W, p, q, _⟩ := IsCofilteredOrEmpty.cone_objs R S
  exact ⟨W.right, W.hom, p.right, q.right, StructuredArrow.w p, StructuredArrow.w q⟩

set_option backward.isDefEq.respectTransparency false in
theorem reindexSection_restrict (G : SemiSimplexCategory ⥤ SemiSimplexCategory)
    (θ : 𝟭 SemiSimplexCategory ⟶ G)
    {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (τ : G.op ⋙ D ⟶ D) (hτ : ∀ n, τ.app n = D.map (θ.app n.unop).op)
    (j : D ⟶ G.op ⋙ D)
    (c : pullbackFunctor τ ⋙ pullbackFunctor j ≅ 𝟭 _)
    (e : RingedToposMorphism.Iso ((Ringed τ).comp (Ringed j))
      (RingedToposMorphism.id (SimplicialSpaceEtaleSite.structureSheaf D)))
    (he : e.toGeometricIso.beta =
        @Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _ c (Type (u + 1)) _
          (topology D) (topology (G.op ⋙ D)) (topology D)
          (pullbackFunctor_isSiteMorphism τ).1 (pullbackFunctor_isSiteMorphism j).1 inferInstance ≪≫
        Functor.sheafPushforwardContinuousId _ _)
    (A : Sheaf (topology D) (Type (u + 1))) (U : SimplicialSpaceEtaleSite D)
    (x : A.obj.obj (op U))
    {W : SimplicialSpaceEtaleSite (G.op ⋙ D)}
    (s : U ⟶ (pullbackFunctor j).obj W)
    (m : W ⟶ (pullbackFunctor τ).obj U)
    (hs : s ≫ (pullbackFunctor j).map m = c.inv.app U) :
    (e.toGeometricIso.alpha.inv.app A ≫ (Ringed j).geometric.L.map
      ((reindexEtaNatTrans G D θ τ hτ).app A)).hom.app (op U) x =
      ((Ringed j).geometric.L.obj
          ((simplicialSpaceEtaleSiteReindexRinged G D).geometric.L.obj A)).obj.map
        s.op
        (((Ringed j).geometric.adj.unit.app
            ((simplicialSpaceEtaleSiteReindexRinged G D).geometric.L.obj A)).hom.app
          (op W)
          (((simplicialSpaceEtaleSiteReindexInverseImageIso G D).inv.app A).hom.app
            (op W)
            (A.obj.map ((reindexFunctor G D).map m ≫
              (pullbackReindexSquareNatTrans G D θ τ hτ).app U).op x))) := by
  rw [reindexSection_apply G θ τ hτ j c e he A U x, ← hs]
  let B := (simplicialSpaceEtaleSiteReindexRinged G D).geometric.L.obj A
  let unitj := (Ringed j).geometric.adj.unit.app B
  let iota := (simplicialSpaceEtaleSiteReindexInverseImageIso G D).inv.app A
  refine (CategoryTheory.Functor.map_comp_apply ((Ringed j).geometric.L.obj B).obj
    ((pullbackFunctor j).map m).op s.op _).trans ?_
  refine congrArg (ConcreteCategory.hom (((Ringed j).geometric.L.obj B).obj.map s.op)) ?_
  refine (NatTrans.naturality_apply unitj.hom m.op _).symm.trans ?_
  refine congrArg (ConcreteCategory.hom (unitj.hom.app (op W))) ?_
  refine (NatTrans.naturality_apply iota.hom m.op _).symm.trans ?_
  refine congrArg (ConcreteCategory.hom (iota.hom.app (op W))) ?_
  exact (CategoryTheory.Functor.map_comp_apply A.obj
    ((pullbackReindexSquareNatTrans G D θ τ hτ).app U).op
    ((reindexFunctor G D).map m).op x).symm

end HodgeAtoms.Stack
