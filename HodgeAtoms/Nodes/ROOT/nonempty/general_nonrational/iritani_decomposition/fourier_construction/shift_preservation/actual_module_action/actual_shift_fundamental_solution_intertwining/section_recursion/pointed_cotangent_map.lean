module
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.square_calculus

public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
variable {X Y Z T U : Scheme.{0}} [X.Over S] [Y.Over S] [Z.Over S]

/-- The absolute cotangent map evaluated on compatible families of points. -/
def pointedCotangentMap (x : T ⟶ X) (y : T ⟶ Y) (f : X ⟶ Y) [f.IsOver S] (hx : x ≫ f = y) :
    (pullback y).obj (Y.relativeDifferentials ℂ) ⟶ (pullback x).obj (X.relativeDifferentials ℂ) :=
  (pullbackCongr hx).inv.app _ ≫ (pullbackComp x f).inv.app _ ≫ (pullback x).map (cotangentMap ℂ f)

theorem pointedCotangentMap_eq (x : T ⟶ X) (y : T ⟶ Y) (f : X ⟶ Y) [f.IsOver S] (hx : x ≫ f = y) :
    pointedCotangentMap x y f hx =
      (pullbackCongr hx.symm).hom.app _ ≫ (pullbackComp x f).inv.app _ ≫
        (pullback x).map (cotangentMap ℂ f) := by
  simp [pointedCotangentMap, pullbackCongr]

/-- Chain rule on compatible cotangent fibres. -/
theorem pointedCotangentMap_comp (x : T ⟶ X) (y : T ⟶ Y) (z : T ⟶ Z)
    (f : X ⟶ Y) (l : Y ⟶ Z) (m : X ⟶ Z) [f.IsOver S] [l.IsOver S] [m.IsOver S]
    (hx : x ≫ f = y) (hy : y ≫ l = z) (hz : x ≫ m = z)
    (he : f ≫ l = m) :
    pointedCotangentMap y z l hy ≫ pointedCotangentMap x y f hx =
      pointedCotangentMap x z m hz := by
  subst m
  have e := Stack.pullbackComp_assoc_of_eq (g := f) (h := l) rfl hx hz hy (Z.relativeDifferentials ℂ)
  have er : (pullbackCongr (rfl : f ≫ l = f ≫ l)).hom.app (Z.relativeDifferentials ℂ) = 𝟙 _ := by
    simp [pullbackCongr]
  rw [er, Category.comp_id] at e
  unfold pointedCotangentMap
  rw [cotangentMap_comp ℂ f l]
  rw [← cancel_epi ((pullbackCongr hz).hom.app (Z.relativeDifferentials ℂ)),
    ← cancel_epi ((pullbackComp x (f ≫ l)).hom.app (Z.relativeDifferentials ℂ)),
    ← cancel_epi ((pullback x).map ((pullbackComp f l).hom.app (Z.relativeDifferentials ℂ)))]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Functor.map_comp]
  rw [← Category.assoc, ← Category.assoc, Category.assoc _ ((pullbackComp x (f ≫ l)).hom.app _), e]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [← (pullbackCongr hx).hom.naturality_assoc, Iso.hom_inv_id_app_assoc,
    ← (pullbackComp x f).hom.naturality_assoc, Iso.hom_inv_id_app_assoc]
  rw [← Category.assoc ((pullback x).map ((pullbackComp f l).hom.app _)),
    ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

/-- The identity acts trivially on a cotangent fibre. -/
theorem pointedCotangentMap_id (x : T ⟶ X) :
    pointedCotangentMap x x (𝟙 X) (Category.comp_id x) = 𝟙 _ := by
  let d := pointedCotangentMap x x (𝟙 X) (Category.comp_id x)
  have : IsIso d := by unfold d pointedCotangentMap; rw [cotangentMap_id]; infer_instance
  change d = _
  rw [← cancel_epi d, Category.comp_id]
  exact pointedCotangentMap_comp x x x (𝟙 X) (𝟙 X) (𝟙 X) _ _ _ (Category.comp_id _)

/-- Restrict the cotangent comparison to a new test scheme. -/
theorem pointedCotangentMap_restrict (x : T ⟶ X) (y : T ⟶ Y) (f : X ⟶ Y)
    [f.IsOver S] (hx : x ≫ f = y)
    (u : U ⟶ T) (a : U ⟶ X) (b : U ⟶ Y) (ha : u ≫ x = a) (hb : u ≫ y = b) (he : a ≫ f = b) :
    (pullback u).map (pointedCotangentMap x y f hx) ≫
      (pullbackComp u x).hom.app _ ≫ (pullbackCongr ha).hom.app _ =
    (pullbackComp u y).hom.app _ ≫ (pullbackCongr hb).hom.app _ ≫
      pointedCotangentMap a b f he := by
  have e := Stack.pullbackComp_assoc_of_eq hx ha hb he (Y.relativeDifferentials ℂ)
  unfold pointedCotangentMap
  rw [← cancel_epi ((pullback u).map
    ((pullbackComp x f).hom.app (Y.relativeDifferentials ℂ) ≫ (pullbackCongr hx).hom.app _))]
  rw [← Category.assoc, ← Category.assoc _ ((pullbackComp u y).hom.app _),
    ← Category.assoc _ ((pullbackCongr hb).hom.app _)]
  rw [← Functor.map_comp, Category.assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app_assoc,
    Category.assoc _ ((pullbackComp u y).hom.app _), e]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [← (pullbackCongr ha).hom.naturality, ← (pullbackComp u x).hom.naturality_assoc]
  rfl

end HodgeAtoms
