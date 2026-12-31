module

public import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms
public import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.AlgebraicGeometry.AffineSpace
import StacksFrontier.AlgebraicGeometry.Variety.RationalPointsHomExt

public section
open AlgebraicGeometry CategoryTheory MonoidalCategory Scheme.Modules
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
variable (X : Over S) [IsReduced X.left] [LocallyOfFiniteType X.hom]

/-- On a reduced complex scheme locally of finite type, functions are
determined by their values on all complex points. -/
theorem complexPoints_detect_globalSections (s t : Γ(X.left, ⊤))
    (h : ∀ x : 𝟙_ (Over S) ⟶ X, x.left.appTop s = x.left.appTop t) : s = t := by
  let A : Over S := Over.mk (𝔸(Unit; S) ↘ S)
  let a (r : Γ(X.left, ⊤)) : X ⟶ A :=
    Over.homMk (AffineSpace.homOfVector X.hom (fun _ : Unit => r))
      (AffineSpace.homOfVector_over _ _)
  have ha (r : Γ(X.left, ⊤)) (i : Unit) :
      (a r).left.appTop (AffineSpace.coord S i) = r :=
    AffineSpace.homOfVector_appTop_coord X.hom (fun _ : Unit => r) i
  have e : a s = a t := by
    have : IsSeparated A.hom := inferInstanceAs (IsSeparated (𝔸(Unit; S) ↘ S))
    have : LocallyOfFiniteType A.hom := inferInstanceAs (LocallyOfFiniteType (𝔸(Unit; S) ↘ S))
    apply Stacks.Varieties.overHom_ext_of_points
    intro x
    apply Over.OverMorphism.ext
    apply AffineSpace.hom_ext
    · exact (x ≫ a s).w.trans (x ≫ a t).w.symm
    · intro i
      change (x.left ≫ (a s).left).appTop _ = (x.left ≫ (a t).left).appTop _
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        CommRingCat.comp_apply, ha, ha, h]
  exact (ha s ()).symm.trans ((congrArg (fun f : X ⟶ A =>
    f.left.appTop (AffineSpace.coord S ())) e).trans (ha t ()))

/-- Endomorphisms of an invertible sheaf can be compared on complex fibres. -/
theorem complexPoints_detect_lineEnd (L : X.left.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X.left L]
    (f g : L ⟶ L) (h : ∀ x : 𝟙_ (Over S) ⟶ X,
      (pullback x.left).map f = (pullback x.left).map g) : f = g := by
  obtain ⟨s, rfl, -⟩ := existsUnique_globalSectionsSmul_eq L f
  obtain ⟨t, rfl, -⟩ := existsUnique_globalSectionsSmul_eq L g
  apply congrArg (globalSectionsSmul L)
  apply complexPoints_detect_globalSections X
  intro x
  have e := h x
  rw [pullback_map_globalSectionsSmul, pullback_map_globalSectionsSmul] at e
  exact globalSectionsSmul_injective _ e

/-- Fibrewise detection of maps between finite sums of a common line. -/
theorem complexPoints_detect_sums {J K : Type} [Fintype J] [Fintype K]
    (L : X.left.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X.left L]
    {M N : X.left.Modules}
    (i : J → (L ⟶ M)) (r : J → (M ⟶ L)) (hi : ∑ j, r j ≫ i j = 𝟙 _)
    (p : K → (N ⟶ L)) (s : K → (L ⟶ N)) (hp : ∑ k, p k ≫ s k = 𝟙 _)
    (f g : M ⟶ N) (h : ∀ x : 𝟙_ (Over S) ⟶ X,
      (pullback x.left).map f = (pullback x.left).map g) : f = g := by
  have he (j : J) (k : K) : i j ≫ f ≫ p k = i j ≫ g ≫ p k := by
    apply complexPoints_detect_lineEnd X L
    intro x
    simp only [Functor.map_comp, h]
  calc
    f = (∑ j, r j ≫ i j) ≫ f ≫ ∑ k, p k ≫ s k := by rw [hi, hp, Category.id_comp, Category.comp_id]
    _ = (∑ j, r j ≫ i j) ≫ g ≫ ∑ k, p k ≫ s k := by
      simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc, reassoc_of% he]
    _ = g := by rw [hi, hp, Category.id_comp, Category.comp_id]

end HodgeAtoms
