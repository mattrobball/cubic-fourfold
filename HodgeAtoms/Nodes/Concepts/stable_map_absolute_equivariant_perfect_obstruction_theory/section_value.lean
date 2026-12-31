module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.homotopy_reindex_counit_cells
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.simplicial_space_etale_site_reindex.api
import TauCeti.CategoryTheory.Adjunction.Mates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.identity
public noncomputable section

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

open SimplicialSpaceEtaleSite

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

theorem reindexSection_transpose
    {A B : Type*} [Category A] [Category B]
    {Lt : A ⥤ B} {Rt : B ⥤ A} {Lj : B ⥤ A} {Rj : A ⥤ B}
    (at' : Lt ⊣ Rt) (aj : Lj ⊣ Rj) (LS : A ⥤ B)
    (σ : 𝟭 A ⟶ Lt ⋙ Lj) (ηθ : Lt ⟶ LS) (F : A) :
    σ.app F ≫ Lj.map (ηθ.app F) =
      at'.homEquiv F (LS.obj F) (ηθ.app F) ≫ Rt.map (aj.unit.app (LS.obj F)) ≫
        (conjugateEquiv (at'.comp aj) (Adjunction.id (C := A)) σ).app (Lj.obj (LS.obj F)) := by
  have h : (at'.comp aj).homEquiv F (Lj.obj (LS.obj F)) (Lj.map (ηθ.app F)) =
      at'.homEquiv F (LS.obj F) (ηθ.app F) ≫ Rt.map (aj.unit.app (LS.obj F)) := by
    rw [← Adjunction.homEquiv_naturality_right, Adjunction.comp_homEquiv]
    exact congrArg (at'.homEquiv F _)
      ((aj.homEquiv_unit _ _ _).trans (aj.unit.naturality (ηθ.app F)).symm)
  refine Eq.trans ?_ (Eq.trans ((Adjunction.id (C := A)).homEquiv_unit F (Lj.obj (LS.obj F))
    (σ.app F ≫ Lj.map (ηθ.app F))).symm ?_)
  · exact (Category.id_comp _).symm
  exact (Adjunction.homEquiv_conjugateEquiv (at'.comp aj) (Adjunction.id (C := A)) σ (Lj.map (ηθ.app F))).symm.trans
    ((congrArg (· ≫ _) h).trans (Category.assoc _ _ _))

set_option backward.isDefEq.respectTransparency false in
theorem reindexSection_apply (G : SemiSimplexCategory ⥤ SemiSimplexCategory)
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
    (x : A.obj.obj (op U)) :
    (e.toGeometricIso.alpha.inv.app A ≫ (Ringed j).geometric.L.map
      ((reindexEtaNatTrans G D θ τ hτ).app A)).hom.app (op U) x =
      ((Ringed j).geometric.L.obj
          ((simplicialSpaceEtaleSiteReindexRinged G D).geometric.L.obj A)).obj.map
        (c.inv.app U).op
        (((Ringed j).geometric.adj.unit.app
            ((simplicialSpaceEtaleSiteReindexRinged G D).geometric.L.obj A)).hom.app
          (op ((pullbackFunctor τ).obj U))
          (((simplicialSpaceEtaleSiteReindexInverseImageIso G D).inv.app A).hom.app
            (op ((pullbackFunctor τ).obj U))
            (A.obj.map ((pullbackReindexSquareNatTrans G D θ τ hτ).app U).op x))) := by
  have hbeta : conjugateEquiv ((Ringed τ).geometric.adj.comp (Ringed j).geometric.adj)
      (Adjunction.id (C := Sheaf (topology D) (Type (u + 1)))) e.toGeometricIso.alpha.inv =
      e.toGeometricIso.beta.hom := by
    rw [CategoryTheory.Sheaf.geometricIso_beta_eq_conjugate e.toGeometricIso]
    rfl
  have htr := reindexSection_transpose (Ringed τ).geometric.adj
    (Ringed j).geometric.adj (simplicialSpaceEtaleSiteReindexRinged G D).geometric.L
    e.toGeometricIso.alpha.inv (reindexEtaNatTrans G D θ τ hτ) A
  have hτ' : (Ringed τ).geometric.adj.homEquiv A
        ((simplicialSpaceEtaleSiteReindexRinged G D).geometric.L.obj A)
        ((reindexEtaNatTrans G D θ τ hτ).app A) =
      (reindexMuNatTrans G D θ τ hτ).app A ≫
        (Ringed τ).geometric.R.map
          ((simplicialSpaceEtaleSiteReindexInverseImageIso G D).inv.app A) := by
    have h := reindexEtaNatTrans_homEquiv G D θ τ hτ A _
      (𝟙 ((simplicialSpaceEtaleSiteReindexRinged G D).geometric.L.obj A))
    simpa only [Category.comp_id] using h
  rw [hbeta, hτ', he] at htr
  rw [htr]
  let B := (simplicialSpaceEtaleSiteReindexRinged G D).geometric.L.obj A
  refine Eq.trans ?_ (congrArg (fun y =>
      ConcreteCategory.hom (((Ringed j).geometric.L.obj B).obj.map
          (c.inv.app U).op)
        (ConcreteCategory.hom (((Ringed j).geometric.adj.unit.app B).hom.app
            (op ((pullbackFunctor τ).obj U)))
          (ConcreteCategory.hom
            (((simplicialSpaceEtaleSiteReindexInverseImageIso G D).inv.app A).hom.app
              (op ((pullbackFunctor τ).obj U))) y)))
      (congrArg (fun k : A.obj.obj (op U) ⟶
          A.obj.obj (op ((reindexFunctor G D).obj ((pullbackFunctor τ).obj U))) =>
            ConcreteCategory.hom k x)
        (reindexMuNatTrans_app_app G D θ τ hτ A (op U))))
  rfl

end HodgeAtoms.Stack
