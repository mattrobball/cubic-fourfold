module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.monoidalFunctorTensoratorSquare

public section
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
namespace HodgeAtoms

/-- The braiding axiom at a fixed ordered pair for the given monoidal structure. -/
abbrev PreservesBraidingAt
    {A B : Type*} [Category* A] [Category* B] [MonoidalCategory A] [MonoidalCategory B]
    [BraidedCategory A] [BraidedCategory B] (L : A ⥤ B) (m : L.Monoidal) (X Y : A) : Prop :=
  letI := m
  μ L X Y ≫ L.map (β_ X Y).hom = (β_ (L.obj X) (L.obj Y)).hom ≫ μ L Y X

/-- Transport a braiding equation through a natural isomorphism of composites,
using tensor comparisons at just the two ordered pairs of representatives. -/
theorem braidingOfTensorComparisons
    {C D A B : Type*} [Category* C] [Category* D] [Category* A] [Category* B]
    [MonoidalCategory A] [MonoidalCategory B] [BraidedCategory A] [BraidedCategory B]
    (Q : C ⥤ A) (R : D ⥤ B) (P : C ⥤ D) (L : A ⥤ B) [m : L.Monoidal]
    (e : Q ⋙ L ≅ P ⋙ R) (X Y U V : C) (S T : D)
    (s : Q.obj X ⊗ Q.obj Y ≅ Q.obj U) (t : Q.obj Y ⊗ Q.obj X ≅ Q.obj V)
    (r : R.obj (P.obj X) ⊗ R.obj (P.obj Y) ⟶ R.obj S)
    (w : R.obj (P.obj Y) ⊗ R.obj (P.obj X) ⟶ R.obj T)
    (f : U ⟶ V) (g : S ⟶ T) (a : S ⟶ P.obj U) (b : T ⟶ P.obj V)
    (hs : s.hom ≫ Q.map f = (β_ (Q.obj X) (Q.obj Y)).hom ≫ t.hom)
    (hr : r ≫ R.map g = (β_ (R.obj (P.obj X)) (R.obj (P.obj Y))).hom ≫ w)
    (ha : μ L (Q.obj X) (Q.obj Y) ≫ L.map s.hom ≫ e.hom.app U =
      (e.hom.app X ⊗ₘ e.hom.app Y) ≫ r ≫ R.map a)
    (hb : μ L (Q.obj Y) (Q.obj X) ≫ L.map t.hom ≫ e.hom.app V =
      (e.hom.app Y ⊗ₘ e.hom.app X) ≫ w ≫ R.map b)
    (h : a ≫ P.map f = g ≫ b) :
    PreservesBraidingAt L m (Q.obj X) (Q.obj Y) := by
  exact monoidalFunctorTensoratorSquare (L := L) (X := Q.obj X) (Y := Q.obj Y)
    (P := R.obj (P.obj X)) (Q := R.obj (P.obj Y))
    s t (Q.map f) (e.hom.app X) (e.hom.app Y) (e.hom.app U) (e.hom.app V)
    r w (R.map a) (R.map b) (R.map g) (R.map (P.map f)) hs (e.hom.naturality f)
    ha hb (by rw [← R.map_comp, h, R.map_comp]) hr

end HodgeAtoms
