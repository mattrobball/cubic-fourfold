module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.simplicial_space_etale_site_reindex
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.simplicial_space_etale_site_reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_morphism
public import HodgeAtoms.Nodes.def.stack_layer.global_functions_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.structurePresheaf.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_base_change.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.SimplicialSpaceEtaleSite

universe u

/-- The square of site functors comparing base change along the reindexing
diagram map followed by reindexing with the identity: at a chart over `D`, the
projection of the fibre product back to the chart, over the inclusion of indices. -/
def pullbackReindexSquareNatTrans (G : SemiSimplexCategory ⥤ SemiSimplexCategory)
    (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u})
    (θ : 𝟭 SemiSimplexCategory ⟶ G) (τ : G.op ⋙ D ⟶ D)
    (hτ : ∀ n, τ.app n = D.map (θ.app n.unop).op) :
    pullbackFunctor τ ⋙ reindexFunctor G D ⟶
      𝟭 (SimplicialSpaceEtaleSite D) where
  app U := ObjectProperty.homMk ⟨ObjectProperty.homMk
      (pullback.snd (τ.app
        (ObjectProperty.FullSubcategory.obj U).right).hom
          (ObjectProperty.FullSubcategory.obj U).hom.hom),
    Quiver.Hom.op (θ.app (ObjectProperty.FullSubcategory.obj U).right.unop), by
    have h := congrArg (fun m => m.hom) (hτ (ObjectProperty.FullSubcategory.obj U).right)
    apply ObjectProperty.hom_ext
    change pullback.snd (τ.app (ObjectProperty.FullSubcategory.obj U).right).hom
          (ObjectProperty.FullSubcategory.obj U).hom.hom ≫
        (ObjectProperty.FullSubcategory.obj U).hom.hom =
      pullback.fst (τ.app (ObjectProperty.FullSubcategory.obj U).right).hom
          (ObjectProperty.FullSubcategory.obj U).hom.hom ≫
        (D.map (θ.app (ObjectProperty.FullSubcategory.obj U).right.unop).op).hom
    exact pullback.condition.symm.trans (congrArg (pullback.fst
      (τ.app (ObjectProperty.FullSubcategory.obj U).right).hom
        (ObjectProperty.FullSubcategory.obj U).hom.hom ≫ ·) h)⟩
  naturality {U V} f := by
    apply ObjectProperty.hom_ext
    refine CommaMorphism.ext ?_ ?_
    · apply ObjectProperty.hom_ext
      exact pullback.lift_snd _ _ _
    · show G.op.map f.hom.right ≫ Quiver.Hom.op (θ.app _) =
        Quiver.Hom.op (θ.app _) ≫ f.hom.right
      exact congrArg Quiver.Hom.op (θ.naturality f.hom.right.unop).symm

/-- A sheaf of sets on `D` maps to its restriction along reindexing followed by base
change, by restriction along the projections. -/
def reindexMuNatTrans (G : SemiSimplexCategory ⥤ SemiSimplexCategory)
    (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u})
    (θ : 𝟭 SemiSimplexCategory ⟶ G) (τ : G.op ⋙ D ⟶ D)
    (hτ : ∀ n, τ.app n = D.map (θ.app n.unop).op) :
    𝟭 (Sheaf (topology D) (Type (u + 1))) ⟶
      (reindexFunctor G D).sheafPushforwardContinuous (Type (u + 1))
          (topology (G.op ⋙ D)) (topology D) ⋙
        (ringedToposMorphism τ (pullbackFunctor_isSiteMorphism _)).geometric.R where
  app F := ObjectProperty.homMk
    { app := fun V => F.obj.map ((pullbackReindexSquareNatTrans G D θ τ hτ).app V.unop).op
      naturality := fun V W f => by
        change F.obj.map f ≫ F.obj.map ((pullbackReindexSquareNatTrans G D θ τ hτ).app W.unop).op =
          F.obj.map ((pullbackReindexSquareNatTrans G D θ τ hτ).app V.unop).op ≫
            F.obj.map ((pullbackFunctor τ ⋙ reindexFunctor G D).map f.unop).op
        rw [← F.obj.map_comp, ← F.obj.map_comp]
        exact congrArg F.obj.map (congrArg Quiver.Hom.op
          ((pullbackReindexSquareNatTrans G D θ τ hτ).naturality f.unop).symm) }
  naturality F F' φ := by
    apply ObjectProperty.hom_ext
    refine NatTrans.ext (funext fun V => ?_)
    exact (φ.hom.naturality ((pullbackReindexSquareNatTrans G D θ τ hτ).app V.unop).op).symm

/-- The ring restriction along the projections from the reindexed base change. -/
def reindexMuRing (G : SemiSimplexCategory ⥤ SemiSimplexCategory)
    (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u})
    (θ : 𝟭 SemiSimplexCategory ⟶ G) (τ : G.op ⋙ D ⟶ D)
    (hτ : ∀ n, τ.app n = D.map (θ.app n.unop).op)
    [(pullbackFunctor τ).IsContinuous (topology D) (topology (G.op ⋙ D))] :
    SimplicialSpaceEtaleSite.structureSheaf D ⟶
      ((pullbackFunctor τ).sheafPushforwardContinuous CommRingCat.{u + 1}
          (topology D) (topology (G.op ⋙ D))).obj
        (((reindexFunctor G D).sheafPushforwardContinuous CommRingCat.{u + 1}
          (topology (G.op ⋙ D)) (topology D)).obj (SimplicialSpaceEtaleSite.structureSheaf D)) :=
  ObjectProperty.homMk
    { app := fun V => (SimplicialSpaceEtaleSite.structureSheaf D).obj.map
        ((pullbackReindexSquareNatTrans G D θ τ hτ).app V.unop).op
      naturality := fun V W f => by
        change (SimplicialSpaceEtaleSite.structureSheaf D).obj.map f ≫
            (SimplicialSpaceEtaleSite.structureSheaf D).obj.map
              ((pullbackReindexSquareNatTrans G D θ τ hτ).app W.unop).op =
          (SimplicialSpaceEtaleSite.structureSheaf D).obj.map
              ((pullbackReindexSquareNatTrans G D θ τ hτ).app V.unop).op ≫
            (SimplicialSpaceEtaleSite.structureSheaf D).obj.map
              ((pullbackFunctor τ ⋙ reindexFunctor G D).map f.unop).op
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg (SimplicialSpaceEtaleSite.structureSheaf D).obj.map
          (congrArg Quiver.Hom.op
            ((pullbackReindexSquareNatTrans G D θ τ hτ).naturality f.unop).symm) }

/-- On a function, the inverse of the structure sheaf comparison of reindexing is
the identity. -/
theorem reindexStructureSheafIso_inv_app_toSheafify
    (G : SemiSimplexCategory ⥤ SemiSimplexCategory) (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u})
    (W : SimplicialSpaceEtaleSite (G.op ⋙ D))
    (t : (SimplicialSpaceEtaleSite.structurePresheaf (G.op ⋙ D) ⋙
      commRingUniverseLift.{0, u + 1}).obj (op W)) :
    (reindexStructureSheafIso G D).inv.hom.app (op W)
        ((toSheafify (topology D) (SimplicialSpaceEtaleSite.structurePresheaf D ⋙
          commRingUniverseLift.{0, u + 1})).app (op ((reindexFunctor G D).obj W))
          ((reindexStructurePresheafIso G D).hom.app (op W) t)) =
      (toSheafify (topology (G.op ⋙ D)) (SimplicialSpaceEtaleSite.structurePresheaf (G.op ⋙ D) ⋙
        commRingUniverseLift.{0, u + 1})).app (op W) t := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (reindexStructureSheafIso_hom_toSheafify G D) (op W)) t
  refine (congrArg ((reindexStructureSheafIso G D).inv.hom.app (op W)) h.symm).trans ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (congrArg InducedCategory.Hom.hom (reindexStructureSheafIso G D).hom_inv_id) (op W)) _

/-- Pulling a function back along the projection, read through the reindexing
comparison, is restriction along the reindexing square. -/
theorem reindexStructurePresheafIso_square
    (G : SemiSimplexCategory ⥤ SemiSimplexCategory) (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u})
    (θ : 𝟭 SemiSimplexCategory ⟶ G) (τ : G.op ⋙ D ⟶ D)
    (hτ : ∀ n, τ.app n = D.map (θ.app n.unop).op) (V : SimplicialSpaceEtaleSite D) :
    (Functor.whiskerRight (structurePresheafMap τ) commRingUniverseLift.{0, u + 1}).app (op V) ≫
        (reindexStructurePresheafIso G D).hom.app (op ((pullbackFunctor τ).obj V)) =
      (SimplicialSpaceEtaleSite.structurePresheaf D ⋙ commRingUniverseLift.{0, u + 1}).map
        ((pullbackReindexSquareNatTrans G D θ τ hτ).app V).op := by
  rw [Functor.whiskerRight_app, structurePresheafMap_app]
  rfl

/-- Restricting a function along the projection from the reindexed base change and
identifying structure sheaves pulls the function back. -/
theorem reindexStructureSheafIso_inv_square_toSheafify
    (G : SemiSimplexCategory ⥤ SemiSimplexCategory) (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u})
    (θ : 𝟭 SemiSimplexCategory ⟶ G) (τ : G.op ⋙ D ⟶ D)
    (hτ : ∀ n, τ.app n = D.map (θ.app n.unop).op) (V : SimplicialSpaceEtaleSite D)
    (s : (SimplicialSpaceEtaleSite.structurePresheaf D ⋙
      commRingUniverseLift.{0, u + 1}).obj (op V)) :
    (reindexStructureSheafIso G D).inv.hom.app (op ((pullbackFunctor τ).obj V))
        ((SimplicialSpaceEtaleSite.structureSheaf D).obj.map
          ((pullbackReindexSquareNatTrans G D θ τ hτ).app V).op
          ((toSheafify (topology D) (SimplicialSpaceEtaleSite.structurePresheaf D ⋙
            commRingUniverseLift.{0, u + 1})).app (op V) s)) =
      (toSheafify (topology (G.op ⋙ D)) (SimplicialSpaceEtaleSite.structurePresheaf (G.op ⋙ D) ⋙
        commRingUniverseLift.{0, u + 1})).app (op ((pullbackFunctor τ).obj V))
        ((Functor.whiskerRight (structurePresheafMap τ)
          commRingUniverseLift.{0, u + 1}).app (op V) s) := by
  refine (congrArg ((reindexStructureSheafIso G D).inv.hom.app (op ((pullbackFunctor τ).obj V)))
    ((toSheafify (topology D) (SimplicialSpaceEtaleSite.structurePresheaf D ⋙
      commRingUniverseLift.{0, u + 1})).naturality_apply
      ((pullbackReindexSquareNatTrans G D θ τ hτ).app V).op s).symm).trans ?_
  rw [← ConcreteCategory.congr_hom
    (reindexStructurePresheafIso_square G D θ τ hτ V) s]
  exact reindexStructureSheafIso_inv_app_toSheafify G D ((pullbackFunctor τ).obj V) _

/-- The restriction along the projections, on sections of a sheaf. -/
theorem reindexMuNatTrans_app_app (G : SemiSimplexCategory ⥤ SemiSimplexCategory)
    (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u})
    (θ : 𝟭 SemiSimplexCategory ⟶ G) (τ : G.op ⋙ D ⟶ D)
    (hτ : ∀ n, τ.app n = D.map (θ.app n.unop).op)
    (F : Sheaf (topology D) (Type (u + 1))) (V : (SimplicialSpaceEtaleSite D)ᵒᵖ) :
    ((reindexMuNatTrans G D θ τ hτ).app F).hom.app V =
      F.obj.map ((pullbackReindexSquareNatTrans G D θ τ hτ).app V.unop).op := by
  rfl

/-- The ring restriction along the projections, on sections. -/
theorem reindexMuRing_hom_app (G : SemiSimplexCategory ⥤ SemiSimplexCategory)
    (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u})
    (θ : 𝟭 SemiSimplexCategory ⟶ G) (τ : G.op ⋙ D ⟶ D)
    (hτ : ∀ n, τ.app n = D.map (θ.app n.unop).op)
    [(pullbackFunctor τ).IsContinuous (topology D) (topology (G.op ⋙ D))]
    (V : (SimplicialSpaceEtaleSite D)ᵒᵖ) :
    (reindexMuRing G D θ τ hτ).hom.app V =
      (SimplicialSpaceEtaleSite.structureSheaf D).obj.map
        ((pullbackReindexSquareNatTrans G D θ τ hτ).app V.unop).op := by
  rfl

end HodgeAtoms.Stack.SimplicialSpaceEtaleSite
