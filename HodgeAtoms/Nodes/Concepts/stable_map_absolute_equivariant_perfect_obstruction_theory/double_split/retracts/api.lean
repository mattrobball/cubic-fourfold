module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.doubling.DoubleCechRetracts
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.double_split.site_cells
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.doubling.DoubleCechRetracts

/-! # Constructing retractions on the doubled Cech diagram -/

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open SimplicialSpaceEtaleSite

universe u

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

local notation "EtaCompat" f:arg g:arg η:arg =>
  CategoryStruct.comp
    (CategoryTheory.Functor.map (sheafCompose _ (forget CommRingCat))
      (Adjunction.homEquiv (RingedToposMorphism.ringedInverseDirectAdjunction
        (RingedToposMorphism.geometric g)) _ _ (RingedToposMorphism.structureMap g)))
    (NatTrans.app (conjugateEquiv (GeometricMorphism.adj (RingedToposMorphism.geometric g))
      (GeometricMorphism.adj (RingedToposMorphism.geometric f)) η)
        (CategoryTheory.Functor.obj (sheafCompose _ (forget CommRingCat)) _)) =
    CategoryTheory.Functor.map (sheafCompose _ (forget CommRingCat))
      (Adjunction.homEquiv (RingedToposMorphism.ringedInverseDirectAdjunction
        (RingedToposMorphism.geometric f)) _ _ (RingedToposMorphism.structureMap f))

variable {Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
  {δ : Y ⟶ semiSimplexDoubleFunctor.op ⋙ Y}
  {hp : δ ≫ semiSimplexDoubleMap₁ Y = 𝟙 Y} {hq : δ ≫ semiSimplexDoubleMap₂ Y = 𝟙 Y}

/-- To give a retraction for the doubled diagram it is enough to give one for any base change
isomorphisms of the two doubled projections with their common section. -/
theorem doubleCechRetracts_of_baseChange
    (M : SheafOfModules.{u+1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf Y)))
    (H : ∀ (e : RingedToposMorphism.Iso ((Ringed (semiSimplexDoubleMap₁ Y)).comp (Ringed δ))
          (RingedToposMorphism.id (SimplicialSpaceEtaleSite.structureSheaf Y)))
        (_ : IsBaseChangeRetraction (semiSimplexDoubleMap₁ Y) δ e)
        (f : RingedToposMorphism.Iso ((Ringed (semiSimplexDoubleMap₂ Y)).comp (Ringed δ))
          (RingedToposMorphism.id (SimplicialSpaceEtaleSite.structureSheaf Y)))
        (_ : IsBaseChangeRetraction (semiSimplexDoubleMap₂ Y) δ f)
        (i j : (RingedToposMorphism.id (SimplicialSpaceEtaleSite.structureSheaf Y)).geometric.L ⟶
          ((simplicialSpaceEtaleSiteReindexRinged semiSimplexDoubleFunctor Y).comp
            (Ringed δ)).geometric.L)
        (_ : i = e.toGeometricIso.alpha.inv ≫ Functor.whiskerRight
          (reindexEtaNatTrans semiSimplexDoubleFunctor Y semiSimplexDoubleTheta₁
            (semiSimplexDoubleMap₁ Y) (semiSimplexDoubleMap₁_app Y)) (Ringed δ).geometric.L)
        (_ : j = f.toGeometricIso.alpha.inv ≫ Functor.whiskerRight
          (reindexEtaNatTrans semiSimplexDoubleFunctor Y semiSimplexDoubleTheta₂
            (semiSimplexDoubleMap₂ Y) (semiSimplexDoubleMap₂_app Y)) (Ringed δ).geometric.L)
        (hi : EtaCompat (RingedToposMorphism.id (SimplicialSpaceEtaleSite.structureSheaf Y))
          ((simplicialSpaceEtaleSiteReindexRinged semiSimplexDoubleFunctor Y).comp (Ringed δ)) i)
        (hj : EtaCompat (RingedToposMorphism.id (SimplicialSpaceEtaleSite.structureSheaf Y))
          ((simplicialSpaceEtaleSiteReindexRinged semiSimplexDoubleFunctor Y).comp (Ringed δ)) j),
        ∃ r : (modulePullback (SimplicialSpaceEtaleSite.structureSheaf Y)
            (SimplicialSpaceEtaleSite.structureSheaf Y) ((simplicialSpaceEtaleSiteReindexRinged
            semiSimplexDoubleFunctor Y).comp (Ringed δ))).obj M ⟶ M,
          (modulePullbackMapOfEta i hi).app M ≫ r = (modulePullbackIdIso
            (SimplicialSpaceEtaleSite.structureSheaf Y)).hom.app M ∧
          (modulePullbackMapOfEta j hj).app M ≫ r = 0) :
    DoubleCechRetracts Y δ hp hq M := by
  intro hi hj
  have he := (exists_ringed_retraction_canonical (semiSimplexDoubleMap₁ Y) δ hp).choose_spec.choose_spec
  have hf := (exists_ringed_retraction_canonical (semiSimplexDoubleMap₂ Y) δ hq).choose_spec.choose_spec
  exact H _ (isBaseChangeRetraction_of_beta _ _ _ _ he.1 he.2) _
    (isBaseChangeRetraction_of_beta _ _ _ _ hf.1 hf.2) _ _ rfl rfl hi hj

/-- Having a retraction for the doubled diagram is invariant under isomorphism of modules. -/
theorem DoubleCechRetracts.of_iso
    {M N : SheafOfModules.{u+1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf Y))}
    (φ : M ≅ N) (h : DoubleCechRetracts Y δ hp hq M) : DoubleCechRetracts Y δ hp hq N := by
  intro hi hj
  obtain ⟨r, h₁, h₂⟩ := h hi hj
  refine ⟨(modulePullback (SimplicialSpaceEtaleSite.structureSheaf Y)
    (SimplicialSpaceEtaleSite.structureSheaf Y)
    ((simplicialSpaceEtaleSiteReindexRinged semiSimplexDoubleFunctor Y).comp (Ringed δ))).map
      φ.inv ≫ r ≫ φ.hom, ?_, ?_⟩
  · rw [← NatTrans.naturality_assoc, reassoc_of% h₁, NatTrans.naturality_assoc,
      Functor.id_map, φ.inv_hom_id]
    exact Category.comp_id _
  · rw [← NatTrans.naturality_assoc, reassoc_of% h₂, zero_comp, comp_zero]

end HodgeAtoms.Stack
