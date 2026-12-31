module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.homotopy_reindex_counit_cells
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.simplicial_space_etale_site_reindex.api
import TauCeti.CategoryTheory.Adjunction.Mates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence

/-! # The map of inverse images of a projection on the class of a section

The value of `reindexCounitEta` on the generator obtained from a section over a
chart of the diagram by restriction along a map into its pullback. -/

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

open SimplicialSpaceEtaleSite

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

/-- The transpose of `σ ≫ (ηθ ▷ L_j)` is the transpose of `ηθ`, followed by the unit of `j`
and the conjugate of `σ`. -/
private theorem adjunctionTranspose_whisker
    {A B C : Type*} [Category A] [Category B] [Category C]
    {Lp : A ⥤ C} {Rp : C ⥤ A} {Lt : A ⥤ B} {Rt : B ⥤ A} {Lj : B ⥤ C} {Rj : C ⥤ B}
    (ap : Lp ⊣ Rp) (at' : Lt ⊣ Rt) (aj : Lj ⊣ Rj) (LS : A ⥤ B)
    (σ : Lp ⟶ Lt ⋙ Lj) (ηθ : Lt ⟶ LS) (F : A) :
    ap.homEquiv F (Lj.obj (LS.obj F)) (σ.app F ≫ Lj.map (ηθ.app F)) =
      at'.homEquiv F (LS.obj F) (ηθ.app F) ≫ Rt.map (aj.unit.app (LS.obj F)) ≫
        (conjugateEquiv (at'.comp aj) ap σ).app (Lj.obj (LS.obj F)) := by
  have h : (at'.comp aj).homEquiv F (Lj.obj (LS.obj F)) (Lj.map (ηθ.app F)) =
      at'.homEquiv F (LS.obj F) (ηθ.app F) ≫ Rt.map (aj.unit.app (LS.obj F)) := by
    rw [← Adjunction.homEquiv_naturality_right, Adjunction.comp_homEquiv]
    exact congrArg (at'.homEquiv F _)
      ((aj.homEquiv_unit _ _ _).trans (aj.unit.naturality (ηθ.app F)).symm)
  exact (Adjunction.homEquiv_conjugateEquiv (at'.comp aj) ap σ (Lj.map (ηθ.app F))).symm.trans
    ((congrArg (· ≫ _) h).trans (Category.assoc _ _ _))

set_option backward.isDefEq.respectTransparency false in
/-- The value of `reindexCounitEta` on the generator given by the restriction along `r`
of a section `x` over `U`: it is the class of `x`, carried to the chart of the
reindexed diagram, restricted along `r` and the composition comparison. -/
theorem reindexCounitEta_app_generator (G : SemiSimplexCategory ⥤ SemiSimplexCategory)
    (θ : 𝟭 SemiSimplexCategory ⟶ G)
    {D Dm : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (τ : G.op ⋙ D ⟶ D) (hτ : ∀ n, τ.app n = D.map (θ.app n.unop).op)
    (j : Dm ⟶ G.op ⋙ D) (π : Dm ⟶ D) (hπ : π = j ≫ τ)
    (σP : RingedToposMorphism.Iso (Ringed π) ((Ringed τ).comp (Ringed j)))
    (hσP : σP.toGeometricIso.beta =
      eqToIso (congrArg (fun m => (Ringed m).geometric.R) hπ) ≪≫
        (@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
          (pullbackFunctorCompIso τ j) (Type (u + 1)) _
          (topology D) (topology (G.op ⋙ D)) (topology Dm)
          (pullbackFunctor_isSiteMorphism τ).1 (pullbackFunctor_isSiteMorphism j).1
          (pullbackFunctor_isSiteMorphism (j ≫ τ)).1).symm)
    (A : Sheaf (topology D) (Type (u + 1))) (U : SimplicialSpaceEtaleSite D)
    (x : A.obj.obj (op U)) {W : SimplicialSpaceEtaleSite Dm}
    (r : W ⟶ (pullbackFunctor π).obj U) :
    ((reindexCounitEta G θ τ hτ j π σP).app A).hom.app (op W)
        (((Ringed π).geometric.L.obj A).obj.map r.op
          (((Ringed π).geometric.adj.unit.app A).hom.app (op U) x)) =
      ((Ringed j).geometric.L.obj
          ((simplicialSpaceEtaleSiteReindexRinged G D).geometric.L.obj A)).obj.map
        (r ≫ eqToHom (congrArg (fun m => (pullbackFunctor m).obj U) hπ) ≫
          (pullbackFunctorCompIso τ j).inv.app U).op
        (((Ringed j).geometric.adj.unit.app
            ((simplicialSpaceEtaleSiteReindexRinged G D).geometric.L.obj A)).hom.app
          (op ((pullbackFunctor τ).obj U))
          (((simplicialSpaceEtaleSiteReindexInverseImageIso G D).inv.app A).hom.app
            (op ((pullbackFunctor τ).obj U))
            (A.obj.map ((pullbackReindexSquareNatTrans G D θ τ hτ).app U).op x))) := by
  subst hπ
  rw [eqToHom_refl, Category.id_comp]
  have hbeta : conjugateEquiv ((Ringed τ).geometric.adj.comp (Ringed j).geometric.adj)
      (Ringed (j ≫ τ)).geometric.adj σP.toGeometricIso.alpha.hom = σP.toGeometricIso.beta.inv := by
    rw [CategoryTheory.Sheaf.geometricIso_beta_eq_conjugate σP.toGeometricIso]
    rfl
  have htr := adjunctionTranspose_whisker (Ringed (j ≫ τ)).geometric.adj (Ringed τ).geometric.adj
    (Ringed j).geometric.adj (simplicialSpaceEtaleSiteReindexRinged G D).geometric.L
    σP.toGeometricIso.alpha.hom (reindexEtaNatTrans G D θ τ hτ) A
  have hτ' : (Ringed τ).geometric.adj.homEquiv A
        ((simplicialSpaceEtaleSiteReindexRinged G D).geometric.L.obj A)
        ((reindexEtaNatTrans G D θ τ hτ).app A) =
      (reindexMuNatTrans G D θ τ hτ).app A ≫
        (Ringed τ).geometric.R.map
          ((simplicialSpaceEtaleSiteReindexInverseImageIso G D).inv.app A) := by
    have h := reindexEtaNatTrans_homEquiv G D θ τ hτ A _
      (𝟙 ((simplicialSpaceEtaleSiteReindexRinged G D).geometric.L.obj A))
    simpa only [Category.comp_id] using h
  have hbinv : σP.toGeometricIso.beta.inv =
      (@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
        (pullbackFunctorCompIso τ j) (Type (u + 1)) _
        (topology D) (topology (G.op ⋙ D)) (topology Dm)
        (pullbackFunctor_isSiteMorphism τ).1 (pullbackFunctor_isSiteMorphism j).1
        (pullbackFunctor_isSiteMorphism (j ≫ τ)).1).hom := by
    rw [hσP]
    exact Category.comp_id _
  rw [hbeta, hτ', hbinv] at htr
  rw [reindexCounitEta_def]
  refine (((σP.toGeometricIso.alpha.hom ≫
    (show ((Ringed τ).comp (Ringed j)).geometric.L ⟶
        ((simplicialSpaceEtaleSiteReindexRinged G D).comp (Ringed j)).geometric.L from
      Functor.whiskerRight (reindexEtaNatTrans G D θ τ hτ) (Ringed j).geometric.L)).app
        A).hom.naturality_apply r.op _).trans ?_
  refine Eq.trans ?_ (CategoryTheory.Functor.map_comp_apply ((Ringed j).geometric.L.obj
    ((simplicialSpaceEtaleSiteReindexRinged G D).geometric.L.obj A)).obj
      ((pullbackFunctorCompIso τ j).inv.app U).op r.op _).symm
  refine congrArg (ConcreteCategory.hom (((Ringed j).geometric.L.obj
    ((simplicialSpaceEtaleSiteReindexRinged G D).geometric.L.obj A)).obj.map r.op)) ?_
  have key := congrArg (fun m => m.hom.app (op U) x) htr
  refine Eq.trans ?_ (key.trans ?_)
  · exact (congrArg (fun m : A ⟶ (Ringed (j ≫ τ)).geometric.R.obj
        ((Ringed j).geometric.L.obj
          ((simplicialSpaceEtaleSiteReindexRinged G D).geometric.L.obj A)) => m.hom.app (op U) x)
      ((Ringed (j ≫ τ)).geometric.adj.homEquiv_unit A _
        (σP.toGeometricIso.alpha.hom.app A ≫ (Ringed j).geometric.L.map
          ((reindexEtaNatTrans G D θ τ hτ).app A)))).symm
  · let B := (simplicialSpaceEtaleSiteReindexRinged G D).geometric.L.obj A
    refine Eq.trans ?_ (congrArg (fun y =>
      ConcreteCategory.hom (((Ringed j).geometric.L.obj B).obj.map
          ((pullbackFunctorCompIso τ j).inv.app U).op)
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
