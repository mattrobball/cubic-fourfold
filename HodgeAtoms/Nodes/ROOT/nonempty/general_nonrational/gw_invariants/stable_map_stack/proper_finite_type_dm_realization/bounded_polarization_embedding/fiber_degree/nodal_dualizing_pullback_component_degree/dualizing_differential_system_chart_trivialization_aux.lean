module

public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous

import Mathlib.Algebra.Category.ModuleCat.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.Grp.Basic

public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct

namespace HodgeAtoms

universe u

/-- The inverse of the associated-sheaf map of an isomorphism sends an associated section to the
associated section of the inverse linear equivalence. -/
theorem tilde_functor_mapIso_inv_app_toOpen {R : CommRingCat.{u}} {M N : ModuleCat.{u} R}
    (e : M ≅ N) (x : N) :
    Scheme.Modules.Hom.app ((tilde.functor R).mapIso e).inv (⊤ : (Spec R).Opens)
        (tilde.toOpen N ⊤ x) =
      tilde.toOpen M ⊤ (e.inv x) := by
  rw [Functor.mapIso_inv]
  exact TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen (f := e.inv) (U := ⊤) (m := x)

/-- The associated-sheaf map of an isomorphism sends an associated section to the associated
section of the linear equivalence. -/
theorem tilde_functor_mapIso_hom_app_toOpen {R : CommRingCat.{u}} {M N : ModuleCat.{u} R}
    (e : M ≅ N) (x : M) :
    Scheme.Modules.Hom.app ((tilde.functor R).mapIso e).hom (⊤ : (Spec R).Opens)
        (tilde.toOpen M ⊤ x) =
      tilde.toOpen N ⊤ (e.hom x) := by
  rw [Functor.mapIso_hom]
  exact TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen (f := e.hom) (U := ⊤) (m := x)

/-- An isomorphism of module sheaves cancels on sections over an open subset. -/
theorem modules_iso_inv_app_hom_app {X : Scheme.{u}} {M N : X.Modules}
    (e : M ≅ N) (U : X.Opens) (x : Γ(M, U)) :
    Scheme.Modules.Hom.app e.inv U (Scheme.Modules.Hom.app e.hom U x) = x := by
  have hsplit : ∀ {A B C : X.Modules} (φ : A ⟶ B) (ψ : B ⟶ C) (y : Γ(A, U)),
      Scheme.Modules.Hom.app (φ ≫ ψ) U y =
        Scheme.Modules.Hom.app ψ U (Scheme.Modules.Hom.app φ U y) :=
    fun φ ψ y => (congrArg (fun θ => θ y) (Scheme.Modules.Hom.comp_app φ ψ)).trans
      (ConcreteCategory.comp_apply _ _ _)
  have h : Scheme.Modules.Hom.app (e.hom ≫ e.inv) U x = x := by
    rw [e.hom_inv_id, Scheme.Modules.Hom.id_app]
    rfl
  rw [hsplit] at h
  exact h

/-- An isomorphism of module sheaves cancels on sections over an open subset. -/
theorem modules_iso_hom_app_inv_app {X : Scheme.{u}} {M N : X.Modules}
    (e : M ≅ N) (U : X.Opens) (x : Γ(N, U)) :
    Scheme.Modules.Hom.app e.hom U (Scheme.Modules.Hom.app e.inv U x) = x := by
  have hsplit : ∀ {A B C : X.Modules} (φ : A ⟶ B) (ψ : B ⟶ C) (y : Γ(A, U)),
      Scheme.Modules.Hom.app (φ ≫ ψ) U y =
        Scheme.Modules.Hom.app ψ U (Scheme.Modules.Hom.app φ U y) :=
    fun φ ψ y => (congrArg (fun θ => θ y) (Scheme.Modules.Hom.comp_app φ ψ)).trans
      (ConcreteCategory.comp_apply _ _ _)
  have h : Scheme.Modules.Hom.app (e.inv ≫ e.hom) U x = x := by
    rw [e.inv_hom_id, Scheme.Modules.Hom.id_app]
    rfl
  rw [hsplit] at h
  exact h

/-- The generator of a rank-one trivialization is the inverse coordinate isomorphism applied to
the unit section at the identity object of the slice over the trivializing open subset. -/
theorem trivializationGenerator_eq_coordinateIso_inv_app {X : Scheme.{u}} (M : X.Modules)
    {U : X.Opens}
    (t : SheafOfModules.free (R := X.ringCatSheaf.over U) PUnit ≅ M.over U) :
    Scheme.Modules.trivializationGenerator M t =
      (Scheme.Modules.trivializationCoordinateIso M t).inv.val.app
        (Opposite.op (Over.mk (𝟙 U))) (1 : Γ(X, U)) := by
  apply (Scheme.Modules.trivializationCoordinate M t (𝟙 U)).injective
  rw [Scheme.Modules.trivializationCoordinate_trivializationGenerator]
  have hcoord := Scheme.Modules.trivializationCoordinate_apply M t (𝟙 U)
    ((Scheme.Modules.trivializationCoordinateIso M t).inv.val.app
      (Opposite.op (Over.mk (𝟙 U))) (1 : Γ(X, U)))
  have h1 : (Scheme.Modules.trivializationCoordinateIso M t).hom.val.app
      (Opposite.op (Over.mk (𝟙 U)))
      ((Scheme.Modules.trivializationCoordinateIso M t).inv.val.app
        (Opposite.op (Over.mk (𝟙 U))) (1 : Γ(X, U))) = (1 : Γ(X, U)) :=
    Iso.inv_hom_id_apply ((SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _).mapIso
      (Scheme.Modules.trivializationCoordinateIso M t) |>.app
        (Opposite.op (Over.mk (𝟙 U)))) (1 : Γ(X, U))
  exact (h1.symm).trans hcoord.symm

/-- On the identity object of the slice over `U`, the functor `overFunctor` acts on sections by
the original module homomorphism over `U`. -/
theorem overFunctor_map_val_app_mk_one {X : Scheme.{u}} (U : X.Opens) {M N : X.Modules}
    (f : M ⟶ N) :
    (((SheafOfModules.overFunctor X.ringCatSheaf U).map f).val.app
      (Opposite.op (Over.mk (𝟙 U)))) = f.val.app (Opposite.op U) := rfl

end HodgeAtoms
