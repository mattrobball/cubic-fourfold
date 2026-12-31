module
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.free.api
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.free.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cross_prism

public section
open CategoryTheory
namespace HodgeAtoms.Stack
open PresheafPolynomial
universe u
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Over the tower target the maps from the polynomial tower to the
ordinary polynomial resolution form one simplicial homotopy class. -/
theorem bigJFixed_tower_prism {C : Type u} [SmallCategory C]
    {A B R : Cᵒᵖ ⥤ CommRingCat.{u}} (a : A ⟶ B) (b : B ⟶ R) :
    let T := towerStages a b
    ∃ e : (towerTargetFunctor a).obj (Under.mk b) = towerTarget a b,
    let S := presheafCotangentAugmentedStages b ⋙ Over.post (towerTargetFunctor a) ⋙ Over.map (eqToHom e)
    ∀ f g : T ⟶ S,
      Relation.EqvGen (fun f g => Nonempty (SimplicialObject.Homotopy f g)) f g := by
  obtain ⟨P, adj, ha⟩ := towerResolution_adjunction A
  let U := (Arrow.leftFunc ⋙ forgetFunctor A).prod' (Arrow.rightFunc ⋙ forgetFunctor A)
  let F := towerTargetFunctor a
  let J := Adjunction.adjunctionOfEquivLeft (homEquiv B) (homEquiv_natural B)
  let H := J.toComonad
  let k : ∀ Y, U.obj (F.obj Y) ⟶ U.obj (F.obj (H.obj Y)) :=
    fun Y => (𝟙 _, J.unit.app ((forgetFunctor B).obj Y))
  have kn {Y Z} (g : Y ⟶ Z) : U.map (F.map g) ≫ k Z = k Y ≫ U.map (F.map (H.map g)) := by
    apply Prod.ext
    · rfl
    · exact J.unit.naturality ((forgetFunctor B).map g)
  have ke (Y) : k Y ≫ U.map (F.map (H.ε.app Y)) = 𝟙 _ := by
    apply Prod.ext
    · rfl
    · exact J.right_triangle_components Y
  have kd (Y) : k Y ≫ k (H.obj Y) = k Y ≫ U.map (F.map (H.δ.app Y)) := by
    apply Prod.ext
    · rfl
    · exact J.unit.naturality (J.unit.app ((forgetFunctor B).obj Y))
  let X := towerTarget a b
  let G := adj.toComonad
  let Z := G.simplicialResolution.obj X
  let ε := G.simplicialResolutionAugmentation X
  have eq : towerStages a b =
      Z.toOver X ε.app (fun f => (ε.naturality f).trans (Category.comp_id _)) := by
    let pack (V : SimplicialObject.Augmented (Arrow (Under A))) :
        Σ e : Arrow (Under A), SimplicialObject (Over e) :=
      ⟨V.right, V.left.toOver _ V.hom.app
        (fun f => (V.hom.naturality f).trans (Category.comp_id _))⟩
    exact eq_of_heq (Sigma.mk.inj (congrArg
      (fun W : Arrow (Under A) ⥤ SimplicialObject.Augmented (Arrow (Under A)) =>
        pack (W.obj X)) ha)).2
  have h := adjunctionResolutionOverComparison adj H F k kn ke kd (𝟙 (F.obj (Under.mk b)))
  dsimp only at h
  rw [Over.mapId_eq] at h
  refine ⟨rfl, ?_⟩
  rw [eq, eqToHom_refl, Over.mapId_eq]
  exact h

end HodgeAtoms.Stack
