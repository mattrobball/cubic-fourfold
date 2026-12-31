module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_base_change.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_base_change

/-! # Transport of base-changed charts along equal diagram maps -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.SimplicialSpaceEtaleSite

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Transport of base-changed charts along an equality of diagram maps preserves the
projection to the chart. -/
theorem pullbackFunctor_eqToHom_snd
    {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} {m₁ m₂ : X ⟶ Y} (h : m₁ = m₂)
    (V : SimplicialSpaceEtaleSite Y) :
    (eqToHom (congrArg (fun m => (pullbackFunctor m).obj V) h)).hom.left.hom ≫
        pullback.snd (m₂.app V.obj.right).hom V.obj.hom.hom =
      pullback.snd (m₁.app V.obj.right).hom V.obj.hom.hom := by
  subst h
  exact Category.id_comp _

set_option backward.isDefEq.respectTransparency false in
/-- Transport of base-changed charts along an equality of diagram maps is the identity
on the index. -/
theorem pullbackFunctor_eqToHom_right
    {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} {m₁ m₂ : X ⟶ Y} (h : m₁ = m₂)
    (V : SimplicialSpaceEtaleSite Y) :
    (eqToHom (congrArg (fun m => (pullbackFunctor m).obj V) h)).hom.right = 𝟙 V.obj.right := by
  subst h
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The projection of a base-changed chart to the chart. -/
def pullbackProj {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (a : X ⟶ Y)
    (V : SimplicialSpaceEtaleSite Y) :
    ((pullbackFunctor a).obj V).obj.left ⟶ V.obj.left :=
  ObjectProperty.homMk (pullback.snd (a.app V.obj.right).hom V.obj.hom.hom)

/-- The projection of a base-changed chart is the second projection of the fibre
product. -/
theorem pullbackProj_def {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (a : X ⟶ Y)
    (V : SimplicialSpaceEtaleSite Y) :
    pullbackProj a V =
      ObjectProperty.homMk (pullback.snd (a.app V.obj.right).hom V.obj.hom.hom) := by
  rfl

/-- A map into a base-changed chart is determined by its structure map and its
projection to the chart. -/
theorem pullbackChart_hom_ext {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (a : X ⟶ Y)
    (V : SimplicialSpaceEtaleSite Y) {W : AlgSpace.{u}}
    (f g : W ⟶ ((pullbackFunctor a).obj V).obj.left)
    (h₁ : f ≫ ((pullbackFunctor a).obj V).obj.hom = g ≫ ((pullbackFunctor a).obj V).obj.hom)
    (h₂ : f ≫ pullbackProj a V = g ≫ pullbackProj a V) : f = g := by
  apply ObjectProperty.hom_ext
  apply pullback.hom_ext
  · exact congrArg (fun m => m.hom) h₁
  · exact congrArg (fun m => m.hom) h₂

/-- The projection from a base change is natural in the chart. -/
theorem pullbackFunctor_map_proj {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (a : X ⟶ Y)
    {U V : SimplicialSpaceEtaleSite Y} (g : U ⟶ V) :
    ((pullbackFunctor a).map g).hom.left ≫ pullbackProj a V =
      pullbackProj a U ≫ g.hom.left := by
  apply ObjectProperty.hom_ext
  exact pullback.lift_snd _ _ _

/-- The comparison of the two iterated base changes around a commutative square of
diagram maps. -/
def pullbackSquareApp {D E X F : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (b : D ⟶ E) (c : X ⟶ D) (e : F ⟶ E) (d : X ⟶ F) (w : c ≫ b = d ≫ e)
    (V : SimplicialSpaceEtaleSite E) :
    (pullbackFunctor d).obj ((pullbackFunctor e).obj V) ⟶
      (pullbackFunctor c).obj ((pullbackFunctor b).obj V) :=
  (pullbackFunctorCompIso e d).hom.app V ≫
    eqToHom (congrArg (fun m => (pullbackFunctor m).obj V) w.symm) ≫
    (pullbackFunctorCompIso b c).inv.app V

set_option backward.isDefEq.respectTransparency false in
theorem pullbackSquareApp_def {D E X F : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (b : D ⟶ E) (c : X ⟶ D) (e : F ⟶ E) (d : X ⟶ F) (w : c ≫ b = d ≫ e)
    (V : SimplicialSpaceEtaleSite E) :
    pullbackSquareApp b c e d w V =
      (pullbackFunctorCompIso e d).hom.app V ≫
        eqToHom (congrArg (fun m => (pullbackFunctor m).obj V) w.symm) ≫
        (pullbackFunctorCompIso b c).inv.app V := by
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem pullbackSquareApp_snd {D E X F : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (b : D ⟶ E) (c : X ⟶ D) (e : F ⟶ E) (d : X ⟶ F) (w : c ≫ b = d ≫ e)
    (V : SimplicialSpaceEtaleSite E) :
    (pullbackSquareApp b c e d w V).hom.left.hom ≫
        pullback.snd (c.app V.obj.right).hom
          (pullback.fst (b.app V.obj.right).hom V.obj.hom.hom) ≫
        pullback.snd (b.app V.obj.right).hom V.obj.hom.hom =
      pullback.snd (d.app V.obj.right).hom
          (pullback.fst (e.app V.obj.right).hom V.obj.hom.hom) ≫
        pullback.snd (e.app V.obj.right).hom V.obj.hom.hom := by
  change (pullbackRightPullbackFstIso (e.app V.obj.right).hom V.obj.hom.hom
        (d.app V.obj.right).hom).hom ≫
      (eqToHom (congrArg (fun m => (pullbackFunctor m).obj V) w.symm)).hom.left.hom ≫
      (pullbackRightPullbackFstIso (b.app V.obj.right).hom V.obj.hom.hom
        (c.app V.obj.right).hom).inv ≫
      pullback.snd (c.app V.obj.right).hom
        (pullback.fst (b.app V.obj.right).hom V.obj.hom.hom) ≫
      pullback.snd (b.app V.obj.right).hom V.obj.hom.hom = _
  refine (congrArg (fun z =>
    (pullbackRightPullbackFstIso (e.app V.obj.right).hom V.obj.hom.hom
        (d.app V.obj.right).hom).hom ≫
      (eqToHom (congrArg (fun m => (pullbackFunctor m).obj V) w.symm)).hom.left.hom ≫ z)
    (pullbackRightPullbackFstIso_inv_snd_snd _ _ _)).trans ?_
  refine (congrArg (_ ≫ ·) (pullbackFunctor_eqToHom_snd w.symm V)).trans ?_
  exact pullbackRightPullbackFstIso_hom_snd _ _ _

set_option backward.isDefEq.respectTransparency false in
theorem pullbackSquareApp_right {D E X F : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (b : D ⟶ E) (c : X ⟶ D) (e : F ⟶ E) (d : X ⟶ F) (w : c ≫ b = d ≫ e)
    (V : SimplicialSpaceEtaleSite E) :
    (pullbackSquareApp b c e d w V).hom.right = 𝟙 V.obj.right := by
  change 𝟙 _ ≫ (eqToHom (congrArg (fun m => (pullbackFunctor m).obj V) w.symm)).hom.right ≫
    𝟙 _ = 𝟙 _
  rw [pullbackFunctor_eqToHom_right w.symm V, Category.id_comp]
  exact Category.id_comp _

/-- The comparison of iterated base changes commutes with the projections to the chart. -/
theorem pullbackSquareApp_proj {D E X F : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (b : D ⟶ E) (c : X ⟶ D) (e : F ⟶ E) (d : X ⟶ F) (w : c ≫ b = d ≫ e)
    (V : SimplicialSpaceEtaleSite E) :
    (pullbackSquareApp b c e d w V).hom.left ≫
        pullbackProj c ((pullbackFunctor b).obj V) ≫ pullbackProj b V =
      pullbackProj d ((pullbackFunctor e).obj V) ≫ pullbackProj e V := by
  apply ObjectProperty.hom_ext
  exact pullbackSquareApp_snd b c e d w V

/-- A chart map into a base change is determined by its map of indices and its
projection to the chart. -/
theorem pullbackChart_map_ext {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (a : X ⟶ Y)
    (V : SimplicialSpaceEtaleSite Y) {W : SimplicialSpaceEtaleSite X}
    (f g : W ⟶ (pullbackFunctor a).obj V) (hr : f.hom.right = g.hom.right)
    (hp : f.hom.left ≫ pullbackProj a V = g.hom.left ≫ pullbackProj a V) : f = g := by
  apply ObjectProperty.hom_ext
  refine CommaMorphism.ext ?_ hr
  refine pullbackChart_hom_ext a V _ _ ?_ hp
  have hf := f.hom.w
  have hg := g.hom.w
  rw [hr] at hf
  exact hf.trans hg.symm

end HodgeAtoms.Stack.SimplicialSpaceEtaleSite
