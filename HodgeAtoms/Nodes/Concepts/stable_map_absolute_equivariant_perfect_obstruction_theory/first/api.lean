module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.free.api

import all HodgeAtoms.Nodes.Concepts.presheaf_polynomial_tower_resolution

public section
open CategoryTheory
namespace HodgeAtoms.Stack
open PresheafPolynomial
universe u
set_option backward.isDefEq.respectTransparency false

/-- The first component of the tower adjunction unit exhibits the first
algebra as free on the first family of generators. -/
theorem towerResolution_leftAdjunction {C : Type u} [SmallCategory C]
    (A : Cᵒᵖ ⥤ CommRingCat.{u}) :
    ∃ (L : ((Cᵒᵖ ⥤ Type u) × (Cᵒᵖ ⥤ Type u)) ⥤ Arrow (Under A))
      (adj : L ⊣ (Arrow.leftFunc ⋙ forgetFunctor A).prod' (Arrow.rightFunc ⋙ forgetFunctor A)),
      towerResolution A = adj.toComonad.augmentedSimplicialResolution ∧
      ∀ V, IsIso ((homEquiv A V.1 (L.obj V).left).symm (adj.unit.app V).1) := by
  unfold towerResolution
  refine ⟨_, _, rfl, ?_⟩
  intro V
  change IsIso ((homEquiv A V.1 (freeObj A V.1)).symm
    ((homEquiv A V.1 (freeObj A V.1)) (𝟙 _)))
  rw [Equiv.symm_apply_apply]
  infer_instance

/-- The first coordinates of the tower receive the ordinary polynomial
resolution compatibly with their augmentations. -/
theorem towerLeftComparisonIso {C : Type u} [SmallCategory C]
    {A B R : Cᵒᵖ ⥤ CommRingCat.{u}} (a : A ⟶ B) (b : B ⟶ R) :
    let T := (towerResolution A).obj (towerTarget a b)
    let S := (resolution A).obj (Under.mk a)
    ∃ r : S.left ⟶ T.left ⋙ Arrow.leftFunc,
      IsIso r ∧ ∀ n, HEq (S.hom.app n) (r.app n ≫ (T.hom.app n).left) := by
  obtain ⟨P, adj, ha, hu⟩ := towerResolution_leftAdjunction A
  rw [ha]
  let U := (Arrow.leftFunc ⋙ forgetFunctor A).prod' (Arrow.rightFunc ⋙ forgetFunctor A)
  let F : Arrow (Under A) ⥤ Under A := Arrow.leftFunc
  let J := Adjunction.adjunctionOfEquivLeft (homEquiv A) (homEquiv_natural A)
  let H := adj.toComonad
  let k : ∀ Y, (forgetFunctor A).obj (F.obj Y) ⟶ (forgetFunctor A).obj (F.obj (H.obj Y)) :=
    fun Y => (adj.unit.app (U.obj Y)).1
  have kn {Y Z} (g : Y ⟶ Z) : (forgetFunctor A).map (F.map g) ≫ k Z =
      k Y ≫ (forgetFunctor A).map (F.map (H.map g)) :=
    congrArg Prod.fst (adj.unit.naturality (U.map g))
  have ke (Y) : k Y ≫ (forgetFunctor A).map (F.map (H.ε.app Y)) = 𝟙 _ :=
    congrArg Prod.fst (adj.right_triangle_components Y)
  have kd (Y) : k Y ≫ k (H.obj Y) = k Y ≫ (forgetFunctor A).map (F.map (H.δ.app Y)) :=
    congrArg Prod.fst (adj.unit.naturality (adj.unit.app (U.obj Y)))
  obtain ⟨r, hi, hr⟩ := adjunctionResolutionComparisonWithIso J H F k kn ke kd (towerTarget a b)
  refine ⟨r, hi ?_, fun n => heq_of_eq (hr n)⟩
  intro Z
  let V := (forgetFunctor A).obj (F.obj Z)
  let W := F.obj (H.obj Z)
  let e := (homEquiv A V W).symm (k Z)
  have heq : (J.homEquiv V W).symm (k Z) = e := by
    apply (J.homEquiv V W).injective
    rw [Equiv.apply_symm_apply, J.homEquiv_unit]
    change k Z = homEquiv A V (freeObj A V) (𝟙 _) ≫ (forgetFunctor A).map e
    rw [← homEquiv_natural, Category.id_comp]
    exact ((homEquiv A V W).apply_symm_apply (k Z)).symm
  rw [heq]
  exact hu (U.obj Z)

/-- The first coordinates of the tower receive the ordinary polynomial
resolution compatibly with their augmentations. -/
theorem towerLeftComparison {C : Type u} [SmallCategory C]
    {A B R : Cᵒᵖ ⥤ CommRingCat.{u}} (a : A ⟶ B) (b : B ⟶ R) :
    let T := (towerResolution A).obj (towerTarget a b)
    let S := (resolution A).obj (Under.mk a)
    ∃ r : S.left ⟶ T.left ⋙ Arrow.leftFunc,
      ∀ n, HEq (S.hom.app n) (r.app n ≫ (T.hom.app n).left) := by
  obtain ⟨r, _, hr⟩ := towerLeftComparisonIso a b
  exact ⟨r, hr⟩

end HodgeAtoms.Stack
