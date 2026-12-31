module
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.CategoryTheory.Category.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public section
open CategoryTheory AlgebraicGeometry
universe u
namespace HodgeAtoms
theorem affine_tilde_base_change_map {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (M N : ModuleCat.{u} A) (f : M ⟶ N) :
    let ρ := Spec.map (CommRingCat.ofHom (algebraMap A B))
    let F := tilde.functor (CommRingCat.of B)
    (Scheme.Modules.pullback ρ).map ((tilde.functor (CommRingCat.of A)).map f) ≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso (CommRingCat.ofHom (algebraMap A B))).hom.app N ≫
      F.map (ModuleCat.extendScalarsAlgebraMapIso (S := B) N).hom =
    (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso (CommRingCat.ofHom (algebraMap A B))).hom.app M ≫
      F.map (ModuleCat.extendScalarsAlgebraMapIso (S := B) M).hom ≫
      F.map (ModuleCat.ofHom (f.hom.baseChange B)) := by
  intro ρ F
  have hn := (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso (CommRingCat.ofHom (algebraMap A B))).hom.naturality f
  change (Scheme.Modules.pullback ρ).map ((tilde.functor (CommRingCat.of A)).map f) ≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso (CommRingCat.ofHom (algebraMap A B))).hom.app N =
    (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso (CommRingCat.ofHom (algebraMap A B))).hom.app M ≫
      F.map ((ModuleCat.extendScalars (algebraMap A B)).map f) at hn
  rw [← Category.assoc, hn, Category.assoc, ← F.map_comp,
    ModuleCat.extendScalarsAlgebraMapIso_hom_naturality, F.map_comp, ← Category.assoc]
theorem tilde_base_change_naturality_iso {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (M N : ModuleCat.{u} A) (f : M ⟶ N) :
    let G := Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))
    let F := tilde.functor (CommRingCat.of B)
    let FK := tilde.functor (CommRingCat.of A)
    let η := fun X : ModuleCat.{u} A =>
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso (CommRingCat.ofHom (algebraMap A B))).app X ≪≫
      F.mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := B) X)
    G.map (FK.map f) ≫ (η N).hom = (η M).hom ≫ F.map (ModuleCat.ofHom (f.hom.baseChange B)) := by
  intro G F FK η
  have h := affine_tilde_base_change_map (A := A) (B := B) M N f
  simpa only [η, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc] using h
end HodgeAtoms
