module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.simplicial_space_etale_site_reindex.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.simplicial_space_etale_site_reindex_transport.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.simplicial_space_etale_site_reindex
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.simplicial_space_etale_site_reindex.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.simplicial_space_etale_site_reindex_transport.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_base_change.api

/-! # Components of the projection from a reindexed chart -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.SimplicialSpaceEtaleSite

universe u

variable (G : SemiSimplexCategory ⥤ SemiSimplexCategory)
  (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}) (θ : 𝟭 SemiSimplexCategory ⟶ G)
  (τ : G.op ⋙ D ⟶ D) (hτ : ∀ n, τ.app n = D.map (θ.app n.unop).op)
  {U : SimplicialSpaceEtaleSite D} {W : SimplicialSpaceEtaleSite (G.op ⋙ D)}
  (m : W ⟶ (pullbackFunctor τ).obj U)

/-- The map of spaces of a reindexed chart map followed by the projection is the map of
spaces of the chart map followed by the projection of the fibre product. -/
theorem reindexSquare_comp_hom_left :
    HEq ((reindexFunctor G D).map m ≫ (pullbackReindexSquareNatTrans G D θ τ hτ).app U).hom.left
      (m.hom.left ≫ pullbackProj τ U) := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The indexing map of a reindexed chart map followed by the projection is the vertex
inclusion followed by the indexing map of the chart map. -/
theorem reindexSquare_comp_hom_right :
    HEq ((reindexFunctor G D).map m ≫ (pullbackReindexSquareNatTrans G D θ τ hτ).app U).hom.right
      ((θ.app (ObjectProperty.FullSubcategory.obj W).right.unop).op ≫ m.hom.right) := by
  refine heq_of_eq (Quiver.Hom.unop_inj ?_)
  exact (θ.naturality m.hom.right.unop).symm

section Factorization
variable {Dm : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (j : Dm ⟶ G.op ⋙ D) (π : Dm ⟶ D)
  (hπ : π = j ≫ τ) (U' : SimplicialSpaceEtaleSite D)

set_option backward.isDefEq.respectTransparency false in
/-- Splitting a base change along a factored map, the two projections compose to
the projection for the composite. -/
theorem pullbackSplit_hom_left_proj :
    (eqToHom (congrArg (fun m => (pullbackFunctor m).obj U') hπ) ≫
        (pullbackFunctorCompIso τ j).inv.app U').hom.left ≫
      pullbackProj j ((pullbackFunctor τ).obj U') ≫ pullbackProj τ U' = pullbackProj π U' := by
  subst hπ
  rw [eqToHom_refl, Category.id_comp, pullbackFunctorCompIso_inv_app]
  apply ObjectProperty.hom_ext
  exact pullbackRightPullbackFstIso_inv_snd_snd _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Splitting a base change along a factored map keeps the indexing map. -/
theorem pullbackSplit_hom_right :
    HEq (eqToHom (congrArg (fun m => (pullbackFunctor m).obj U') hπ) ≫
        (pullbackFunctorCompIso τ j).inv.app U').hom.right (𝟙 (ObjectProperty.FullSubcategory.obj U').right) := by
  subst hπ
  rw [eqToHom_refl, Category.id_comp, pullbackFunctorCompIso_inv_app]
  exact heq_of_eq (show (pullbackCompIsoApp τ j U').inv.hom.right = 𝟙 (ObjectProperty.FullSubcategory.obj U').right from rfl)

end Factorization

section Graph
variable {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (j : X ⟶ Y)
  (B : SimplicialSpaceEtaleSite X)
  (hB : IsEtaleSpaceHom ((ObjectProperty.FullSubcategory.obj B).hom ≫ j.app (ObjectProperty.FullSubcategory.obj B).right))

set_option backward.isDefEq.respectTransparency false in
/-- A chart `B` of the source, read as a chart of the target, has a graph map into
its base change through which every map from `B` into a base change factors. -/
theorem exists_pullback_graph_factorization :
    ∃ s : B ⟶ (pullbackFunctor j).obj ⟨⟨(ObjectProperty.FullSubcategory.obj B).left, (ObjectProperty.FullSubcategory.obj B).right, (ObjectProperty.FullSubcategory.obj B).hom ≫ j.app (ObjectProperty.FullSubcategory.obj B).right⟩, hB⟩,
      ∀ (V : SimplicialSpaceEtaleSite Y) (q : B ⟶ (pullbackFunctor j).obj V),
        ∃ m : (⟨⟨(ObjectProperty.FullSubcategory.obj B).left, (ObjectProperty.FullSubcategory.obj B).right, (ObjectProperty.FullSubcategory.obj B).hom ≫ j.app (ObjectProperty.FullSubcategory.obj B).right⟩, hB⟩ :
            SimplicialSpaceEtaleSite Y) ⟶ V,
          q = s ≫ (pullbackFunctor j).map m ∧
            HEq m.hom.left (q.hom.left ≫ pullbackProj j V) ∧ HEq m.hom.right q.hom.right := by
  let W0 : SimplicialSpaceEtaleSite Y :=
    ⟨⟨(ObjectProperty.FullSubcategory.obj B).left, (ObjectProperty.FullSubcategory.obj B).right, (ObjectProperty.FullSubcategory.obj B).hom ≫ j.app (ObjectProperty.FullSubcategory.obj B).right⟩, hB⟩
  have hX : ∀ {n m : SemiSimplexCategoryᵒᵖ} (f : n ⟶ m),
      X.map f ≫ j.app m = j.app n ≫ Y.map f := fun f => j.naturality f
  have hc : (show (ObjectProperty.FullSubcategory.obj B).left.obj ⟶ (X.obj (ObjectProperty.FullSubcategory.obj B).right).obj from (ObjectProperty.FullSubcategory.obj B).hom.hom) ≫
      (j.app (ObjectProperty.FullSubcategory.obj B).right).hom = 𝟙 (ObjectProperty.FullSubcategory.obj B).left.obj ≫
        (show (ObjectProperty.FullSubcategory.obj B).left.obj ⟶ (Y.obj (ObjectProperty.FullSubcategory.obj B).right).obj from (ObjectProperty.FullSubcategory.obj W0).hom.hom) :=
    (Category.id_comp _).symm
  let l : (ObjectProperty.FullSubcategory.obj B).left ⟶ (ObjectProperty.FullSubcategory.obj (pullbackObj j W0)).left := ObjectProperty.homMk
    (pullback.lift (f := (j.app (ObjectProperty.FullSubcategory.obj B).right).hom)
      (g := (show (ObjectProperty.FullSubcategory.obj B).left.obj ⟶ (Y.obj (ObjectProperty.FullSubcategory.obj B).right).obj from (ObjectProperty.FullSubcategory.obj W0).hom.hom))
      (show (ObjectProperty.FullSubcategory.obj B).left.obj ⟶ (X.obj (ObjectProperty.FullSubcategory.obj B).right).obj from (ObjectProperty.FullSubcategory.obj B).hom.hom) (𝟙 (ObjectProperty.FullSubcategory.obj B).left.obj) hc)
  let s : B ⟶ (pullbackFunctor j).obj W0 := ObjectProperty.homMk
    { left := l
      right := (show (ObjectProperty.FullSubcategory.obj B).right ⟶ (ObjectProperty.FullSubcategory.obj (pullbackObj j W0)).right from 𝟙 (ObjectProperty.FullSubcategory.obj B).right)
      w := by
        apply ObjectProperty.hom_ext
        refine (pullback.lift_fst _ _ hc).trans ?_
        change _ = (ObjectProperty.FullSubcategory.obj B).hom.hom ≫ (X.map (𝟙 (ObjectProperty.FullSubcategory.obj B).right)).hom
        rw [X.map_id]
        exact (Category.comp_id _).symm }
  refine ⟨s, fun V q => ?_⟩
  have hq : q.hom.left ≫ (ObjectProperty.FullSubcategory.obj ((pullbackFunctor j).obj V)).hom = (ObjectProperty.FullSubcategory.obj B).hom ≫ X.map q.hom.right :=
    q.hom.w
  have hp : pullbackProj j V ≫ (ObjectProperty.FullSubcategory.obj V).hom =
      (ObjectProperty.FullSubcategory.obj ((pullbackFunctor j).obj V)).hom ≫ j.app (ObjectProperty.FullSubcategory.obj V).right := by
    apply ObjectProperty.hom_ext
    exact pullback.condition.symm
  have hm : (q.hom.left ≫ pullbackProj j V) ≫ (ObjectProperty.FullSubcategory.obj V).hom =
      ((ObjectProperty.FullSubcategory.obj B).hom ≫ j.app (ObjectProperty.FullSubcategory.obj B).right) ≫ Y.map q.hom.right := by
    rw [Category.assoc, hp, reassoc_of% hq]
    exact (congrArg ((ObjectProperty.FullSubcategory.obj B).hom ≫ ·) (hX q.hom.right)).trans
      (Category.assoc _ _ _).symm
  let m : W0 ⟶ V := ObjectProperty.homMk
    { left := q.hom.left ≫ pullbackProj j V, right := q.hom.right, w := hm }
  refine ⟨m, ?_, HEq.rfl, HEq.rfl⟩
  apply ObjectProperty.hom_ext
  refine CommaMorphism.ext ?_ ?_
  · refine pullbackChart_hom_ext j V _ _ ?_ ?_
    · change q.hom.left ≫ (ObjectProperty.FullSubcategory.obj ((pullbackFunctor j).obj V)).hom =
        (s.hom.left ≫ ((pullbackFunctor j).map m).hom.left) ≫ (ObjectProperty.FullSubcategory.obj ((pullbackFunctor j).obj V)).hom
      have h1 : ((pullbackFunctor j).map m).hom.left ≫ (ObjectProperty.FullSubcategory.obj ((pullbackFunctor j).obj V)).hom =
          (ObjectProperty.FullSubcategory.obj ((pullbackFunctor j).obj W0)).hom ≫ X.map m.hom.right :=
        ((pullbackFunctor j).map m).hom.w
      have h2 : s.hom.left ≫ (ObjectProperty.FullSubcategory.obj ((pullbackFunctor j).obj W0)).hom = (ObjectProperty.FullSubcategory.obj B).hom ≫ X.map (𝟙 _) :=
        s.hom.w
      rw [Category.assoc, h1, reassoc_of% h2, hq, X.map_id, Category.id_comp]
      rfl
    · change q.hom.left ≫ pullbackProj j V =
        (s.hom.left ≫ ((pullbackFunctor j).map m).hom.left) ≫ pullbackProj j V
      rw [Category.assoc, pullbackFunctor_map_proj]
      have h3 : s.hom.left ≫ pullbackProj j W0 = 𝟙 _ := by
        apply ObjectProperty.hom_ext
        exact pullback.lift_snd _ _ _
      exact ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ m.hom.left) h3).trans (Category.id_comp _))).symm
  · exact (Category.id_comp _).symm

end Graph

end HodgeAtoms.Stack.SimplicialSpaceEtaleSite
