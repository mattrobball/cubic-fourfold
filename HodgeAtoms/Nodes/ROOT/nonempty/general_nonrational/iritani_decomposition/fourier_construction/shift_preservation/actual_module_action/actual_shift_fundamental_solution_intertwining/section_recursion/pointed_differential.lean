module

public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.BaseChange
import StacksFrontier.AlgebraicGeometry.DeRham.Complex.DifferentialFormsComp
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.square_calculus

public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open Stacks.AlgebraicGeometry.Scheme Stacks.AlgebraicGeometry.Scheme.Hom
namespace HodgeAtoms

variable {A B C X Y Z T U : Scheme.{0}}

/-- Pull the differential of a square back to compatible generalized points. -/
def pointedRelativeDifferential (x : T ⟶ X) (y : T ⟶ Y) (f : X ⟶ Y)
    (p : X ⟶ A) (q : Y ⟶ B) (g : A ⟶ B) (hf : f ≫ q = p ≫ g) (hx : x ≫ f = y) :
    (pullback y).obj (relativeDifferentials q) ⟶ (pullback x).obj (relativeDifferentials p) :=
  (pullbackCongr hx).inv.app _ ≫ (pullbackComp x f).inv.app _ ≫
    (pullback x).map (relativeDifferentialsMap f q p g hf)

/-- Composition of squares acts contravariantly on cotangent fibres. -/
theorem pointedRelativeDifferential_comp (x : T ⟶ X) (y : T ⟶ Y) (z : T ⟶ Z)
    (f : X ⟶ Y) (l : Y ⟶ Z) (m : X ⟶ Z) (p : X ⟶ A) (q : Y ⟶ B) (r : Z ⟶ C)
    (g : A ⟶ B) (h : B ⟶ C) (i : A ⟶ C) (hf : f ≫ q = p ≫ g) (hl : l ≫ r = q ≫ h)
    (hm : m ≫ r = p ≫ i) (hx : x ≫ f = y) (hy : y ≫ l = z) (hz : x ≫ m = z)
    (he : f ≫ l = m) :
    pointedRelativeDifferential y z l q r h hl hy ≫ pointedRelativeDifferential x y f p q g hf hx =
    pointedRelativeDifferential x z m p r i hm hz := by
  subst m
  have e := Stack.pullbackComp_assoc_of_eq (g := f) (h := l) rfl hx hz hy (relativeDifferentials r)
  have er : (pullbackCongr (rfl : f ≫ l = f ≫ l)).hom.app (relativeDifferentials r) = 𝟙 _ := by
    simp [pullbackCongr]
  rw [er, Category.comp_id] at e
  unfold pointedRelativeDifferential
  rw [relativeDifferentialsMap_pullbackComp l f r q p h g i hl hf hm]
  rw [← cancel_epi ((pullbackCongr hz).hom.app (relativeDifferentials r)),
    ← cancel_epi ((pullbackComp x (f ≫ l)).hom.app (relativeDifferentials r)),
    ← cancel_epi ((pullback x).map ((pullbackComp f l).hom.app (relativeDifferentials r)))]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Functor.map_comp]
  rw [← Category.assoc, ← Category.assoc, Category.assoc _ ((pullbackComp x (f ≫ l)).hom.app _), e]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [← (pullbackCongr hx).hom.naturality_assoc, Iso.hom_inv_id_app_assoc,
    ← (pullbackComp x f).hom.naturality_assoc, Iso.hom_inv_id_app_assoc]
  rw [← Category.assoc ((pullback x).map ((pullbackComp f l).hom.app _)),
    ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

/-- For a cartesian square, the induced map of cotangent fibres is invertible. -/
theorem isIso_pointedRelativeDifferential (x : T ⟶ X) (y : T ⟶ Y) (f : X ⟶ Y)
    (p : X ⟶ A) (q : Y ⟶ B) (g : A ⟶ B) (hs : IsPullback f p q g) (hx : x ≫ f = y) :
    IsIso (pointedRelativeDifferential x y f p q g hs.w hx) := by
  have := isIso_relativeDifferentialsMap_of_isPullback f p q g hs
  unfold pointedRelativeDifferential
  infer_instance

/-- Restricting a family of cotangent maps to a new test scheme. -/
theorem pointedRelativeDifferential_restrict (x : T ⟶ X) (y : T ⟶ Y) (f : X ⟶ Y)
    (p : X ⟶ A) (q : Y ⟶ B) (g : A ⟶ B) (hf : f ≫ q = p ≫ g) (hx : x ≫ f = y)
    (u : U ⟶ T) (a : U ⟶ X) (b : U ⟶ Y) (ha : u ≫ x = a) (hb : u ≫ y = b) (he : a ≫ f = b) :
    (pullback u).map (pointedRelativeDifferential x y f p q g hf hx) ≫
      (pullbackComp u x).hom.app _ ≫ (pullbackCongr ha).hom.app _ =
    (pullbackComp u y).hom.app _ ≫ (pullbackCongr hb).hom.app _ ≫
      pointedRelativeDifferential a b f p q g hf he := by
  have e := Stack.pullbackComp_assoc_of_eq hx ha hb he (relativeDifferentials q)
  unfold pointedRelativeDifferential
  rw [← cancel_epi ((pullback u).map
    ((pullbackComp x f).hom.app (relativeDifferentials q) ≫ (pullbackCongr hx).hom.app _))]
  rw [← Category.assoc, ← Category.assoc _ ((pullbackComp u y).hom.app _),
    ← Category.assoc _ ((pullbackCongr hb).hom.app _)]
  rw [← Functor.map_comp, Category.assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app_assoc,
    Category.assoc _ ((pullbackComp u y).hom.app _), e]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [← (pullbackCongr ha).hom.naturality, ← (pullbackComp u x).hom.naturality_assoc]
  rfl

end HodgeAtoms
