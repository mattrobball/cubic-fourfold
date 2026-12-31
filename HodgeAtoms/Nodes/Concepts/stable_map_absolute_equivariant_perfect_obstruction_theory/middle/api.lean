module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.free.api

import StacksFrontier.AlgebraicGeometry.Spaces.Limits.ArrowLimitComponents

import all HodgeAtoms.Nodes.Concepts.cotangent_tower_row

public section
open CategoryTheory
namespace HodgeAtoms.Stack
open PresheafPolynomial
universe u
set_option backward.isDefEq.respectTransparency false

/-- The second coordinates of the tower receive the ordinary polynomial
resolution compatibly with their augmentations. -/
theorem towerMiddleSection {C : Type u} [SmallCategory C]
    {A B R : Cᵒᵖ ⥤ CommRingCat.{u}} (a : A ⟶ B) (b : B ⟶ R) :
    let T := (towerResolution A).obj (towerTarget a b)
    let S := (resolution A).obj (Under.mk (a ≫ b))
    ∃ r : S.left ⟶ T.left ⋙ Arrow.rightFunc,
      ∀ n, HEq (S.hom.app n) (r.app n ≫ (T.hom.app n).right) := by
  obtain ⟨P, adj, ha⟩ := towerResolution_adjunction A
  rw [ha]
  let U := (Arrow.leftFunc ⋙ forgetFunctor A).prod' (Arrow.rightFunc ⋙ forgetFunctor A)
  let F : Arrow (Under A) ⥤ Under A := Arrow.rightFunc
  let J := Adjunction.adjunctionOfEquivLeft (homEquiv A) (homEquiv_natural A)
  let H := adj.toComonad
  let k : ∀ Y, (forgetFunctor A).obj (F.obj Y) ⟶ (forgetFunctor A).obj (F.obj (H.obj Y)) :=
    fun Y => (adj.unit.app (U.obj Y)).2
  have kn {Y Z} (g : Y ⟶ Z) : (forgetFunctor A).map (F.map g) ≫ k Z =
      k Y ≫ (forgetFunctor A).map (F.map (H.map g)) :=
    congrArg Prod.snd (adj.unit.naturality (U.map g))
  have ke (Y) : k Y ≫ (forgetFunctor A).map (F.map (H.ε.app Y)) = 𝟙 _ :=
    congrArg Prod.snd (adj.right_triangle_components Y)
  have kd (Y) : k Y ≫ k (H.obj Y) = k Y ≫ (forgetFunctor A).map (F.map (H.δ.app Y)) :=
    congrArg Prod.snd (adj.unit.naturality (adj.unit.app (U.obj Y)))
  obtain ⟨r, hr⟩ := adjunctionResolutionComparison J H F k kn ke kd (towerTarget a b)
  exact ⟨r, fun n => heq_of_eq (hr n)⟩


/-- Fold the two families of polynomial variables onto the single family
for the composite by resolving the map to the identity arrow. -/
theorem towerMiddleProjection {C : Type u} [SmallCategory C]
    {A B R : Cᵒᵖ ⥤ CommRingCat.{u}} (a : A ⟶ B) (b : B ⟶ R) :
    let T := (towerResolution A).obj (towerTarget a b)
    let S := (resolution A).obj (Under.mk (a ≫ b))
    ∃ r : T.left ⋙ Arrow.rightFunc ⟶ S.left,
      ∀ n, HEq (T.hom.app n).right (r.app n ≫ S.hom.app n) := by
  obtain ⟨P, adj, ha⟩ := towerResolution_adjunction A
  rw [ha]
  let U := (Arrow.leftFunc ⋙ forgetFunctor A).prod' (Arrow.rightFunc ⋙ forgetFunctor A)
  let F : Under A ⥤ Arrow (Under A) := Stacks.CategoryTheory.Arrow.identityFunctor
  let J := Adjunction.adjunctionOfEquivLeft (homEquiv A) (homEquiv_natural A)
  let H := J.toComonad
  let k : ∀ Y, U.obj (F.obj Y) ⟶ U.obj (F.obj (H.obj Y)) :=
    fun Y => (J.unit.app ((forgetFunctor A).obj Y), J.unit.app ((forgetFunctor A).obj Y))
  have kn {Y Z} (g : Y ⟶ Z) : U.map (F.map g) ≫ k Z = k Y ≫ U.map (F.map (H.map g)) := by
    apply Prod.ext <;> exact J.unit.naturality ((forgetFunctor A).map g)
  have ke (Y) : k Y ≫ U.map (F.map (H.ε.app Y)) = 𝟙 _ := by
    apply Prod.ext <;> exact J.right_triangle_components Y
  have kd (Y) : k Y ≫ k (H.obj Y) = k Y ≫ U.map (F.map (H.δ.app Y)) := by
    apply Prod.ext <;> exact J.unit.naturality (J.unit.app ((forgetFunctor A).obj Y))
  let X := towerTarget a b
  let Z := Under.mk (a ≫ b)
  let f : X ⟶ F.obj Z := Arrow.homMk X.hom (𝟙 Z) (Category.comp_id _ |>.trans (Category.comp_id _).symm)
  obtain ⟨r, hr⟩ := adjunctionResolutionComparison adj H F k kn ke kd Z
  let G := adj.toComonad
  let m := G.simplicialResolution.map f ≫ r
  let S := H.simplicialResolution.obj Z
  let q : G.simplicialResolution.obj X ⋙ Arrow.rightFunc ⟶ S :=
    { app := fun n => (m.app n).right
      naturality := fun {n n'} θ => congrArg
        (fun p : (G.simplicialResolution.obj X).obj n ⟶ F.obj (S.obj n') => p.right)
        (m.naturality θ) }
  refine ⟨q, fun n => heq_of_eq ?_⟩
  have h := NatTrans.congr_app (G.augmentedSimplicialResolution.map f).w n
  change (G.simplicialResolution.map f).app n ≫ (G.simplicialResolutionAugmentation (F.obj Z)).app n =
    (G.simplicialResolutionAugmentation X).app n ≫ f at h
  rw [hr n, ← Category.assoc] at h
  have j := congrArg (fun p : (G.simplicialResolution.obj X).obj n ⟶ F.obj Z => p.right) h.symm
  change ((G.simplicialResolutionAugmentation X).app n).right ≫ 𝟙 Z =
    q.app n ≫ (H.simplicialResolutionAugmentation Z).app n at j
  exact (Category.comp_id ((G.simplicialResolutionAugmentation X).app n).right).symm.trans j

/-- The comparison of the second algebra with the ordinary composite
resolution is a map of simplicial augmented algebras. -/
theorem towerMiddleAugmentedMap {C : Type u} [SmallCategory C]
    {A B R : Cᵒᵖ ⥤ CommRingCat.{u}} (a : A ⟶ B) (b : B ⟶ R) :
    Nonempty (towerStages a b ⋙ towerRightAug a b ⟶ presheafCotangentAugmentedStages (a ≫ b)) := by
  let T := (towerResolution A).obj (towerTarget a b)
  let S := (resolution A).obj (Under.mk (a ≫ b))
  obtain ⟨r, hr⟩ := towerMiddleProjection a b
  have h (n) : r.app n ≫ S.hom.app n = (T.hom.app n).right := (eq_of_heq (hr n)).symm
  refine ⟨{ app := fun n => Over.homMk (r.app n) (h n), naturality := ?_ }⟩
  intro n m θ
  apply Over.OverMorphism.ext
  exact r.naturality θ

/-- Apply augmented differentials and pass to the sheafified cochain
complex for the middle term of a polynomial tower. -/
noncomputable def towerMiddleCochainMap {E : Type u} [SmallCategory E]
    {J : GrothendieckTopology E} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {A P R : Sheaf J CommRingCat.{u}} (a : A ⟶ P) (b : P ⟶ R)
    (c : towerStages a.hom b.hom ⋙ towerRightAug a.hom b.hom ⟶
      presheafCotangentAugmentedStages (a.hom ≫ b.hom)) :
    (cotangentTowerRow a b).X₂ ⟶ cotangentCochainComplexOfSheafMap (a ≫ b) :=
  (towerCochainFunctor R).map (Functor.whiskerRight c
    (PresheafCotangent.augmentedDifferentials (a.hom ≫ b.hom)))

end HodgeAtoms.Stack
