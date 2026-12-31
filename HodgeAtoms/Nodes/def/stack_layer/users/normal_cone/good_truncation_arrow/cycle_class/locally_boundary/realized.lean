module

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.functor_class
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Sites.Abelian
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.cycle_class.locally_boundary

/-!
# Classes given by cycles through a common realization

Two classes in degree one which one isomorphism sends to the classes of two sections of a map to the
cycles of a complex are equal exactly when the difference of the sections is locally a boundary.
-/

public section

set_option autoImplicit false

universe u v w t

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}]

/-- An isomorphism of sheaves of abelian groups is injective on sections. -/
private theorem app_injective_of_isIso {X Y : Sheaf J AddCommGrpCat.{w}} (f : X ⟶ Y) (hf : IsIso f) (U : C)
    {a b : X.obj.obj (op U)} (h : f.hom.app (op U) a = f.hom.app (op U) b) : a = b := by
  have hg : ∀ s : X.obj.obj (op U), (inv f).hom.app (op U) (f.hom.app (op U) s) = s := fun s =>
    ConcreteCategory.congr_hom (congrArg (fun q : X ⟶ X => q.hom.app (op U)) (IsIso.hom_inv_id f)) s
  exact (hg a).symm.trans ((congrArg ((inv f).hom.app (op U)) h).trans (hg b))

/-- Two sections `c`, `c'` which an isomorphism `Θ` sends to the values at `z`, `z'` of a map `k`
followed by an isomorphism `Ψ` are equal exactly when `k` takes equal values at `z` and `z'`. -/
private theorem eq_iff_of_values {X X' Y T : Sheaf J AddCommGrpCat.{w}} (Θ : X ⟶ X') (hΘ : IsIso Θ)
    (k : T ⟶ Y) (Ψ : Y ⟶ X') (hΨ : IsIso Ψ) (U : C) {c c' : X.obj.obj (op U)} {z z' : T.obj.obj (op U)}
    (hc : Θ.hom.app (op U) c = (k ≫ Ψ).hom.app (op U) z)
    (hc' : Θ.hom.app (op U) c' = (k ≫ Ψ).hom.app (op U) z') :
    c = c' ↔ k.hom.app (op U) z = k.hom.app (op U) z' := by
  constructor
  · rintro rfl
    exact app_injective_of_isIso Ψ hΨ U (hc.symm.trans hc')
  · intro h
    exact app_injective_of_isIso Θ hΘ U (hc.trans ((congrArg (Ψ.hom.app (op U)) h).trans hc'.symm))

variable [HasDerivedCategory.{t} (Sheaf J AddCommGrpCat.{w})]
  {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
  (F : A ⥤ Sheaf J AddCommGrpCat.{w}) [F.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F]

/-- Let `F` be an exact functor to sheaves of abelian groups and let `x : T ⟶ K.X 1` be a map to the
cycles of a complex `K`. Let `φ : Z ⟶ Z'` and `ρ : K ⟶ Z'` be isomorphisms in the derived category. Two
sections `c`, `c'` of the homology of `F Z` in degree one, which `φ` sends to the images under `ρ` of the
classes of the cycles `x z` and `x z'`, are equal if and only if `x (z - z')` is locally a boundary. -/
theorem homologyClass_eq_iff_locally_boundary {K : CochainComplex A ℤ} {T : A} (x : T ⟶ K.X 1)
    (hx : x ≫ K.d 1 2 = 0) {Z Z' : DerivedCategory A} (φ : Z ⟶ Z') (hφ : IsIso φ)
    (ρ : DerivedCategory.Q.obj K ⟶ Z') (hρ : IsIso ρ) (U : C)
    {c c' : ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj
      (F.mapDerivedCategory.obj Z)).obj.obj (op U)}
    {z z' : (F.obj T).obj.obj (op U)}
    (hc : ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map
        (F.mapDerivedCategory.map φ)).hom.app (op U) c =
      (derivedCycleClass ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) (F.map x)
          (map_cycle_d F K x hx) ≫
        (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map
          (F.mapDerivedCategoryFactors.inv.app K ≫ F.mapDerivedCategory.map ρ)).hom.app (op U) z)
    (hc' : ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map
        (F.mapDerivedCategory.map φ)).hom.app (op U) c' =
      (derivedCycleClass ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) (F.map x)
          (map_cycle_d F K x hx) ≫
        (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map
          (F.mapDerivedCategoryFactors.inv.app K ≫ F.mapDerivedCategory.map ρ)).hom.app (op U) z') :
    c = c' ↔ ∃ S ∈ J U, ∀ ⦃W : C⦄ (f : W ⟶ U), S f → ∃ a : (F.obj (K.X 0)).obj.obj (op W),
      (F.map (K.d 0 1)).hom.app (op W) a =
        (F.map x).hom.app (op W) ((F.obj T).obj.map f.op (z - z')) :=
  (eq_iff_of_values _ inferInstance _ _ inferInstance U hc hc').trans
    (derivedCycleClass_eq_iff_locally ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) (F.map x)
      (map_cycle_d F K x hx) z z')

end HodgeAtoms.Stack
