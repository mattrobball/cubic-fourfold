module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.simplicial_space_etale_site_reindex.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_morphism.api
import HodgeAtoms.Nodes.def.stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.underlying_inverse_image_identification.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers

/-! # The map from base change along a vertex inclusion to reindexing

For a natural inclusion `θ : 𝟭 ⟶ G` of indices, restriction along the projection
from base change into the reindexed diagram back to the original chart gives a map
of inverse images from the ringed-topos morphism of the diagram map to the
reindexing morphism. It respects the structure maps. -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe w u

set_option backward.isDefEq.respectTransparency false in
/-- Passing to underlying sheaves of sets commutes with the transpose of a ring map
under the inverse and direct image adjunction. -/
theorem sheafCompose_map_ringedInverseDirect_homEquiv
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (g : GeometricMorphism J K) (A : Sheaf J CommRingCat.{w}) (B : Sheaf K CommRingCat.{w})
    (σ : (ringedInverseImage g).obj A ⟶ B) :
    (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv A B σ) =
      g.adj.homEquiv _ _
        ((RingedToposMorphism.underlyingInverseImageIdentification g).hom.app A ≫
          (sheafCompose K (forget CommRingCat.{w})).map σ) := by
  let : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  have h := (RingedToposMorphism.ringedHomEquivalenceUnderlyingAgreement g A B).1 σ
  exact (Category.comp_id _).symm.trans h

/-- A transpose followed by the conjugate of a map of left adjoints is the other
transpose of the composite with that map. -/
private theorem homEquiv_comp_conjugateEquiv_app
    {C D : Type*} [Category C] [Category D] {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (η : L₂ ⟶ L₁) {X : C} {Y : D} (f : L₁.obj X ⟶ Y) :
    adj₁.homEquiv X Y f ≫ (conjugateEquiv adj₁ adj₂ η).app Y =
      adj₂.homEquiv X Y (η.app X ≫ f) := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Category.assoc,
    (conjugateEquiv adj₁ adj₂ η).naturality, ← Category.assoc, unit_conjugateEquiv,
    Category.assoc, ← Functor.map_comp]

namespace SimplicialSpaceEtaleSite

/-- The map of inverse images from base change along a vertex inclusion to
reindexing. -/
def reindexEtaNatTrans (G : SemiSimplexCategory ⥤ SemiSimplexCategory)
    (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u})
    (θ : 𝟭 SemiSimplexCategory ⟶ G) (τ : G.op ⋙ D ⟶ D)
    (hτ : ∀ n, τ.app n = D.map (θ.app n.unop).op) :
    (ringedToposMorphism τ (pullbackFunctor_isSiteMorphism _)).geometric.L ⟶
      (simplicialSpaceEtaleSiteReindexRinged G D).geometric.L :=
  let π := (ringedToposMorphism τ (pullbackFunctor_isSiteMorphism _)).geometric
  (Functor.leftUnitor π.L).inv ≫
    Functor.whiskerRight (reindexMuNatTrans G D θ τ hτ ≫
      Functor.whiskerRight (simplicialSpaceEtaleSiteReindexInverseImageIso G D).inv π.R) π.L ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (simplicialSpaceEtaleSiteReindexRinged G D).geometric.L π.adj.counit ≫
    (Functor.rightUnitor _).hom

/-- The transpose of the comparison of inverse images, followed by a map, is
restriction along the projections followed by the direct image of the map. -/
theorem reindexEtaNatTrans_homEquiv (G : SemiSimplexCategory ⥤ SemiSimplexCategory)
    (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u})
    (θ : 𝟭 SemiSimplexCategory ⟶ G) (τ : G.op ⋙ D ⟶ D)
    (hτ : ∀ n, τ.app n = D.map (θ.app n.unop).op) (F : Sheaf (topology D) (Type (u + 1)))
    (H : Sheaf (topology (G.op ⋙ D)) (Type (u + 1)))
    (f : (simplicialSpaceEtaleSiteReindexRinged G D).geometric.L.obj F ⟶ H) :
    let π := (ringedToposMorphism τ (pullbackFunctor_isSiteMorphism _)).geometric
    π.adj.homEquiv F H ((reindexEtaNatTrans G D θ τ hτ).app F ≫ f) =
      (reindexMuNatTrans G D θ τ hτ).app F ≫
        π.R.map ((simplicialSpaceEtaleSiteReindexInverseImageIso G D).inv.app F ≫ f) := by
  intro π
  have h : (reindexEtaNatTrans G D θ τ hτ).app F =
      (π.adj.homEquiv F ((simplicialSpaceEtaleSiteReindexRinged G D).geometric.L.obj F)).symm
        ((reindexMuNatTrans G D θ τ hτ).app F ≫
          π.R.map ((simplicialSpaceEtaleSiteReindexInverseImageIso G D).inv.app F)) := by
    rw [Adjunction.homEquiv_counit]
    simp only [reindexEtaNatTrans, NatTrans.comp_app, Functor.leftUnitor_inv_app,
      Functor.whiskerRight_app, Functor.associator_hom_app, Functor.whiskerLeft_app,
      Functor.rightUnitor_hom_app, Category.id_comp]
    rfl
  rw [h, Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, Category.assoc,
    ← Functor.map_comp]

/-- The comparison of inverse images respects the structure maps. -/
theorem reindexEtaNatTrans_ringCompat (G : SemiSimplexCategory ⥤ SemiSimplexCategory)
    (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u})
    (θ : 𝟭 SemiSimplexCategory ⟶ G) (τ : G.op ⋙ D ⟶ D)
    (hτ : ∀ n, τ.app n = D.map (θ.app n.unop).op) :
    let π := ringedToposMorphism τ (pullbackFunctor_isSiteMorphism _)
    let S := simplicialSpaceEtaleSiteReindexRinged G D
    (sheafCompose (topology D) (forget CommRingCat.{u + 1})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction S.geometric).homEquiv _ _
          S.structureMap) ≫
      (conjugateEquiv S.geometric.adj π.geometric.adj (reindexEtaNatTrans G D θ τ hτ)).app
        ((sheafCompose (topology (G.op ⋙ D)) (forget CommRingCat.{u + 1})).obj
          (structureSheaf (G.op ⋙ D))) =
      (sheafCompose (topology D) (forget CommRingCat.{u + 1})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction π.geometric).homEquiv _ _
          π.structureMap) := by
  intro π S
  have key : (reindexMuNatTrans G D θ τ hτ).app
        ((sheafCompose (topology D) (forget CommRingCat.{u + 1})).obj (structureSheaf D)) ≫
      π.geometric.R.map ((sheafCompose (topology (G.op ⋙ D)) (forget CommRingCat.{u + 1})).map
        (reindexStructureSheafIso G D).inv) =
      π.geometric.adj.homEquiv _ _
        ((RingedToposMorphism.underlyingInverseImageIdentification π.geometric).hom.app
            (structureSheaf D) ≫
          (sheafCompose (topology (G.op ⋙ D)) (forget CommRingCat.{u + 1})).map
            π.structureMap) := by
    refine Eq.trans ?_ (sheafCompose_map_ringedInverseDirect_homEquiv π.geometric _ _
      π.structureMap)
    apply ObjectProperty.hom_ext
    refine NatTrans.ext (funext fun V => ?_)
    let : (pullbackFunctor τ).IsContinuous (topology D) (topology (G.op ⋙ D)) :=
      (pullbackFunctor_isSiteMorphism τ).1
    let : RepresentablyFlat (pullbackFunctor τ) := (pullbackFunctor_isSiteMorphism τ).2
    let e := ringedDirectImageIsoGeneral τ (structureSheaf (G.op ⋙ D))
    let lift := commRingUniverseLift.{0, u + 1}
    let T := ((pullbackFunctor τ).sheafPushforwardContinuous CommRingCat.{u + 1}
      (topology D) (topology (G.op ⋙ D))).obj (structureSheaf (G.op ⋙ D))
    let h : structurePresheaf D ⋙ lift ⟶ T.obj :=
      Functor.whiskerRight (structurePresheafMap τ) lift ≫
        Functor.whiskerLeft (pullbackFunctor τ).op
          (toSheafify (topology (G.op ⋙ D)) (structurePresheaf (G.op ⋙ D) ⋙ lift))
    let hSheaf := ((sheafificationAdjunction (topology D) CommRingCat.{u + 1}).homEquiv
      (structurePresheaf D ⋙ lift) T).symm h
    have hσ : (RingedToposMorphism.ringedInverseDirectAdjunction π.geometric).homEquiv _ _
        π.structureMap = hSheaf ≫ e.1.hom :=
      ringedToposMorphism_structureMap_transpose τ (pullbackFunctor_isSiteMorphism τ)
    have hring : reindexMuRing G D θ τ hτ ≫
          ((pullbackFunctor τ).sheafPushforwardContinuous CommRingCat.{u + 1}
            (topology D) (topology (G.op ⋙ D))).map (reindexStructureSheafIso G D).inv =
        hSheaf := by
      apply ((sheafificationAdjunction (topology D) CommRingCat.{u + 1}).homEquiv
        (structurePresheaf D ⋙ lift) T).injective
      refine Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm
      refine (Adjunction.homEquiv_unit _ _ _ _).trans ?_
      refine NatTrans.ext (funext fun W => ?_)
      refine ConcreteCategory.hom_ext _ _ fun s => ?_
      let z := (toSheafify (topology D) (structurePresheaf D ⋙
        commRingUniverseLift.{0, u + 1})).app W s
      change (reindexStructureSheafIso G D).inv.hom.app
          (op ((pullbackFunctor τ).obj W.unop))
          ((reindexMuRing G D θ τ hτ).hom.app W z) = _
      rw [reindexMuRing_hom_app]
      exact reindexStructureSheafIso_inv_square_toSheafify G D θ τ hτ W.unop s
    have h' : (sheafCompose (topology D) (forget CommRingCat.{u + 1})).map
          ((reindexMuRing G D θ τ hτ ≫
            ((pullbackFunctor τ).sheafPushforwardContinuous CommRingCat.{u + 1}
              (topology D) (topology (G.op ⋙ D))).map (reindexStructureSheafIso G D).inv) ≫ e.1.hom) =
        (sheafCompose (topology D) (forget CommRingCat.{u + 1})).map
          ((RingedToposMorphism.ringedInverseDirectAdjunction π.geometric).homEquiv _ _
            π.structureMap) := by
      rw [hring]
      exact congrArg _ hσ.symm
    have h'' := congrArg (fun m => m.hom.app V) h'
    refine Eq.trans ?_ h''
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine Eq.trans ?_ (e.2.down V ((reindexStructureSheafIso G D).inv.hom.app
      (op ((pullbackFunctor τ).obj V.unop))
      ((reindexMuRing G D θ τ hτ).hom.app V x))).symm
    change (reindexStructureSheafIso G D).inv.hom.app
        (op ((pullbackFunctor τ).obj V.unop))
        (((reindexMuNatTrans G D θ τ hτ).app ((sheafCompose (topology D)
          (forget CommRingCat.{u + 1})).obj (structureSheaf D))).hom.app V x) = _
    rw [reindexMuNatTrans_app_app, reindexMuRing_hom_app]
    rfl
  rw [sheafCompose_map_ringedInverseDirect_homEquiv S.geometric,
    sheafCompose_map_ringedInverseDirect_homEquiv π.geometric, ← key,
    simplicialSpaceEtaleSiteReindexRinged_structureMap_underlying]
  refine (homEquiv_comp_conjugateEquiv_app S.geometric.adj π.geometric.adj
    (reindexEtaNatTrans G D θ τ hτ) _).trans ?_
  refine (reindexEtaNatTrans_homEquiv G D θ τ hτ _ _ _).trans ?_
  congr 2
  exact Iso.inv_hom_id_app_assoc (simplicialSpaceEtaleSiteReindexInverseImageIso G D) _ _

end SimplicialSpaceEtaleSite
end HodgeAtoms.Stack
