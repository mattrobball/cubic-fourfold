module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import TauCeti.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.HomCongr

public section
namespace HodgeAtoms.Stack
open CategoryTheory MonoidalCategory Limits

universe v w u z

/-- A change of coefficient acts by postcomposition on the curried kernel
whenever the tensor comparison is natural in the coefficient module. -/
theorem dmTraceKernel_coefficientLaw
    {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {T : Type z} [Category.{w} T] {J : Type*} [Category* J]
    (L : T ⥤ C) (S : J ⥤ T) (G : J ⥤ C)
    {E : T} {D V : C} [ExactPairing V D]
    (k : D ⟶ L.obj E) (c : (S ⋙ L) ⋙ tensorLeft V ≅ G)
    {M N : J} (α : M ⟶ N) (x : E ⟶ S.obj M) :
    tensorLeftHomEquiv (𝟙_ C) V D (L.obj (S.obj N))
      ((ρ_ D).hom ≫ k ≫ L.map (x ≫ S.map α)) ≫ c.hom.app N =
    (tensorLeftHomEquiv (𝟙_ C) V D (L.obj (S.obj M))
      ((ρ_ D).hom ≫ k ≫ L.map x) ≫ c.hom.app M) ≫ G.map α := by
  have hn : (V ◁ L.map (S.map α)) ≫ c.hom.app N = c.hom.app M ≫ G.map α :=
    c.hom.naturality α
  rw [L.map_comp, ← Category.assoc k, ← Category.assoc (ρ_ D).hom,
    tensorLeftHomEquiv_naturality, Category.assoc, hn, Category.assoc]

end HodgeAtoms.Stack
