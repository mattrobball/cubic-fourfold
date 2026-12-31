module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeRestrictionSectionPair
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeRestrictionSectionPair
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_base_change

public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
universe u
open SimplicialSpaceEtaleSite

variable {D E : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}

/-- Base change of total-site arrows leaves the indexing arrow unchanged. -/
theorem pullbackFunctor_map_right (d : D ⟶ E) {U V : SimplicialSpaceEtaleSite E} (f : U ⟶ V) :
    ((pullbackFunctor d).map f).hom.right = f.hom.right := by
  rfl

/-- The inverse chart comparison is vertical. -/
theorem degreePullbackSquareIso_inv_right (d : D ⟶ E) (n : SemiSimplexCategoryᵒᵖ)
    (V : AlgebraicSpaceEtaleObject (ofAlgSpace (E.obj n)).toSchPseudofunctor) :
    ((degreePullbackSquareIso d n).inv.app V).hom.right = 𝟙 n :=
  SimplicialSpaceEtaleSite.degreeSquareIso_inv_app_right d n V

/-- The cartesian chart over a face also receives lifts from spaces that need
not be étale over the source degree. -/
theorem fiberPullbackMap_lift (k : SemiSimplexCategoryᵒᵖ) (V : SimplicialSpaceEtaleSite E)
    (φ : k ⟶ V.obj.right) (Z : AlgSpace.{u}) (a : Z ⟶ E.obj k) (b : Z ⟶ V.obj.left)
    (w : a ≫ E.map φ = b ≫ V.obj.hom) :
    let t := fiberPullbackMap k V φ
    t.hom.right = φ ∧
      ∃ l : Z ⟶ (fiberPullback k V φ).V,
        l ≫ ((degreeInclusion E k).obj (fiberPullback k V φ)).obj.hom = a ∧
        l ≫ t.hom.left = b := by
  intro t
  let fst : (fiberPullback k V φ).V ⟶ E.obj k :=
    ObjectProperty.homMk (pullback.fst (E.map φ).hom V.obj.hom.hom)
  have hf : ((degreeInclusion E k).obj (fiberPullback k V φ)).obj.hom = fst := by
    apply InducedCategory.hom_ext
    ext T x
    rfl
  let l : Z ⟶ (fiberPullback k V φ).V :=
    ObjectProperty.homMk (pullback.lift a.hom b.hom (congrArg InducedCategory.Hom.hom w))
  refine ⟨rfl, l, ?_, ?_⟩
  · rw [hf]
    apply InducedCategory.hom_ext
    exact pullback.lift_fst _ _ _
  · apply InducedCategory.hom_ext
    exact pullback.lift_snd _ _ _

end HodgeAtoms.Stack
