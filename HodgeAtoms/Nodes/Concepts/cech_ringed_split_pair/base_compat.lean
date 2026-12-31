module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_pullback_site
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_base_change.api
import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.PseudonaturalityClosure
import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.RightAdjointComparison
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism

/-!
# Two retractions with a common base map, compared on étale sites
-/

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open SimplicialSpaceEtaleSite (pullbackFunctor pullbackObj pullbackFunctorCompIso)

universe u

/-- A map of étale objects into a base change `t^* E` is determined by its map of degrees and its
projection to `E`. -/
private theorem pullbackObj_hom_ext {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (t : X ⟶ Y)
    (E : SimplicialSpaceEtaleSite Y) {A : SimplicialSpaceEtaleSite X} (f g : A ⟶ pullbackObj t E)
    (hr : f.hom.right = g.hom.right)
    (hl : f.hom.left.hom ≫ pullback.snd (t.app E.obj.right).hom E.obj.hom.hom =
      g.hom.left.hom ≫ pullback.snd (t.app E.obj.right).hom E.obj.hom.hom) : f = g := by
  apply ObjectProperty.hom_ext
  apply CommaMorphism.ext
  · apply ObjectProperty.hom_ext
    apply pullback.hom_ext
    · have hf : f.hom.left.hom ≫ pullback.fst (t.app E.obj.right).hom E.obj.hom.hom =
          A.obj.hom.hom ≫ (X.map f.hom.right).hom :=
        congrArg (fun m => InducedCategory.Hom.hom m) f.hom.w
      have hg : g.hom.left.hom ≫ pullback.fst (t.app E.obj.right).hom E.obj.hom.hom =
          A.obj.hom.hom ≫ (X.map g.hom.right).hom :=
        congrArg (fun m => InducedCategory.Hom.hom m) g.hom.w
      exact hf.trans ((congrArg (fun r => A.obj.hom.hom ≫ (X.map r).hom) hr).trans hg.symm)
    · exact hl
  · exact hr

/-- The comparison of successive base changes with the base change along the composite is compatible
with the projections to the original object. -/
private theorem pullbackFunctorCompIso_hom_app_snd {X Y Z : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (a : X ⟶ Y) (b : Z ⟶ X) (E : SimplicialSpaceEtaleSite Y) :
    ((pullbackFunctorCompIso a b).hom.app E).hom.right = 𝟙 E.obj.right ∧
      ((pullbackFunctorCompIso a b).hom.app E).hom.left.hom ≫
          pullback.snd ((b ≫ a).app E.obj.right).hom E.obj.hom.hom =
        pullback.snd (b.app E.obj.right).hom (pullbackObj a E).obj.hom.hom ≫
          pullback.snd (a.app E.obj.right).hom E.obj.hom.hom := by
  have h : (pullbackFunctorCompIso a b).hom.app E =
      (SimplicialSpaceEtaleSite.pullbackCompIsoApp a b E).hom :=
    congrArg Iso.hom (CategoryTheory.Iso.ext_inv
      (α := (pullbackFunctorCompIso a b).app E)
      (β := SimplicialSpaceEtaleSite.pullbackCompIsoApp a b E)
      (SimplicialSpaceEtaleSite.pullbackFunctorCompIso_inv_app a b E))
  rw [h]
  exact ⟨rfl, pullbackRightPullbackFstIso_hom_snd _ _ _⟩

/-- The inverse comparison of successive base changes is compatible with the projections to the
original object. -/
private theorem pullbackFunctorCompIso_inv_app_snd {X Y Z : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (a : X ⟶ Y) (b : Z ⟶ X) (E : SimplicialSpaceEtaleSite Y) :
    ((pullbackFunctorCompIso a b).inv.app E).hom.right = 𝟙 E.obj.right ∧
      ((pullbackFunctorCompIso a b).inv.app E).hom.left.hom ≫
          pullback.snd (b.app E.obj.right).hom (pullbackObj a E).obj.hom.hom ≫
            pullback.snd (a.app E.obj.right).hom E.obj.hom.hom =
        pullback.snd ((b ≫ a).app E.obj.right).hom E.obj.hom.hom := by
  rw [SimplicialSpaceEtaleSite.pullbackFunctorCompIso_inv_app]
  exact ⟨rfl, pullbackRightPullbackFstIso_inv_snd_snd _ _ _⟩

/-- Base change of a map of étale objects is compatible with the projections. -/
private theorem pullbackFunctor_map_snd {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (d : X ⟶ Y)
    {E F : SimplicialSpaceEtaleSite Y} (g : E ⟶ F) :
    ((pullbackFunctor d).map g).hom.left.hom ≫
        pullback.snd (d.app F.obj.right).hom F.obj.hom.hom =
      pullback.snd (d.app E.obj.right).hom E.obj.hom.hom ≫ g.hom.left.hom :=
  pullback.lift_snd _ _ _

/-- Let `p₁`, `p₂` be retractions of `d` with `p₁ ≫ t = p₂ ≫ t`. The projections from the iterated
base changes of `t^* E` to `t^* E` agree after comparing both with the base change along
`p₁ ≫ t = p₂ ≫ t`. -/
@[blueprint "pullback_functor_split_pair_compat"]
theorem pullbackFunctor_split_pair_compat {W U V : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (t : U ⟶ V) (p₁ p₂ : W ⟶ U) (d : U ⟶ W)
    (c₁ : pullbackFunctor p₁ ⋙ pullbackFunctor d ≅ 𝟭 _)
    (c₂ : pullbackFunctor p₂ ⋙ pullbackFunctor d ≅ 𝟭 _)
    (h₁ : ∀ E, (c₁.hom.app E).hom.right = 𝟙 E.obj.right ∧
      (c₁.hom.app E).hom.left.hom =
        pullback.snd (d.app E.obj.right).hom ((pullbackFunctor p₁).obj E).obj.hom.hom ≫
          pullback.snd (p₁.app E.obj.right).hom E.obj.hom.hom)
    (h₂ : ∀ E, (c₂.hom.app E).hom.right = 𝟙 E.obj.right ∧
      (c₂.hom.app E).hom.left.hom =
        pullback.snd (d.app E.obj.right).hom ((pullbackFunctor p₂).obj E).obj.hom.hom ≫
          pullback.snd (p₂.app E.obj.right).hom E.obj.hom.hom)
    (E : SimplicialSpaceEtaleSite V) (ψ : pullbackObj (p₁ ≫ t) E ⟶ pullbackObj (p₂ ≫ t) E)
    (hψr : ψ.hom.right = 𝟙 E.obj.right)
    (hψl : ψ.hom.left.hom ≫ pullback.snd ((p₂ ≫ t).app E.obj.right).hom E.obj.hom.hom =
      pullback.snd ((p₁ ≫ t).app E.obj.right).hom E.obj.hom.hom) :
    c₁.hom.app (pullbackObj t E) =
      (pullbackFunctor d).map ((pullbackFunctorCompIso t p₁).hom.app E ≫ ψ ≫
        (pullbackFunctorCompIso t p₂).inv.app E) ≫ c₂.hom.app (pullbackObj t E) := by
  obtain ⟨ar, al⟩ := pullbackFunctorCompIso_hom_app_snd t p₁ E
  obtain ⟨br, bl⟩ := pullbackFunctorCompIso_inv_app_snd t p₂ E
  set a := (pullbackFunctorCompIso t p₁).hom.app E
  set b := (pullbackFunctorCompIso t p₂).inv.app E
  apply pullbackObj_hom_ext
  · refine (h₁ (pullbackObj t E)).1.trans ?_
    change 𝟙 E.obj.right = (a.hom.right ≫ ψ.hom.right ≫ b.hom.right) ≫
      (c₂.hom.app (pullbackObj t E)).hom.right
    rw [ar, hψr, br, (h₂ (pullbackObj t E)).1]
    exact ((Category.comp_id _).trans ((Category.id_comp _).trans (Category.id_comp _))).symm
  · have hd := pullbackFunctor_map_snd d (a ≫ ψ ≫ b)
    change (c₁.hom.app (pullbackObj t E)).hom.left.hom ≫ _ =
      (((pullbackFunctor d).map (a ≫ ψ ≫ b)).hom.left.hom ≫
        (c₂.hom.app (pullbackObj t E)).hom.left.hom) ≫ _
    rw [(h₁ (pullbackObj t E)).2, (h₂ (pullbackObj t E)).2]
    have key : (a ≫ ψ ≫ b).hom.left.hom ≫
        pullback.snd (p₂.app E.obj.right).hom (pullbackObj t E).obj.hom.hom ≫
          pullback.snd (t.app E.obj.right).hom E.obj.hom.hom =
        pullback.snd (p₁.app E.obj.right).hom (pullbackObj t E).obj.hom.hom ≫
          pullback.snd (t.app E.obj.right).hom E.obj.hom.hom := by
      change (a.hom.left.hom ≫ ψ.hom.left.hom ≫ b.hom.left.hom) ≫ _ = _
      refine (Category.assoc _ _ _).trans ((congrArg (a.hom.left.hom ≫ ·)
        ((Category.assoc _ _ _).trans ((congrArg (ψ.hom.left.hom ≫ ·) bl).trans hψl))).trans al)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ (congrArg (((pullbackFunctor d).map (a ≫ ψ ≫ b)).hom.left.hom ≫ ·)
      (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ _) hd.symm)
    exact (congrArg (_ ≫ ·) key.symm).trans (Category.assoc _ _ _).symm

end HodgeAtoms.Stack
