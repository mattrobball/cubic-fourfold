module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.functor_class

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

theorem markedForgetClass {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (K : CochainComplex A ℤ) {T : A} (x : T ⟶ K.X 1) (hx : x ≫ K.d 1 2 = 0)
    {Z : DerivedCategory A} (i : DerivedCategory.Q.obj K ⟶ Z) :
    derivedCycleClass ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
        (F.map x) (map_cycle_d F K x hx) ≫
      (DerivedCategory.homologyFunctor B 1).map
        (F.mapDerivedCategoryFactors.inv.app K ≫ F.mapDerivedCategory.map i) =
    F.map (derivedCycleClass K x hx ≫ (DerivedCategory.homologyFunctor A 1).map i) ≫
      (F.mapDerivedCategoryCompHomologyFunctorIso 1).inv.app Z := by
  let e := F.mapDerivedCategoryCompHomologyFunctorIso 1
  have n : (DerivedCategory.homologyFunctor B 1).map (F.mapDerivedCategory.map i) ≫ e.hom.app Z =
      e.hom.app (DerivedCategory.Q.obj K) ≫ F.map ((DerivedCategory.homologyFunctor A 1).map i) :=
    e.hom.naturality i
  rw [← cancel_mono (e.hom.app Z), Category.assoc, Functor.map_comp, Category.assoc, n]
  rw [Category.assoc (F.map _), Iso.inv_hom_id_app, F.map_comp]
  have h := congrArg (· ≫ F.map ((DerivedCategory.homologyFunctor A 1).map i))
    (derivedCycleClass_functor F K x hx)
  simpa only [Category.assoc, Functor.comp_obj, Category.comp_id] using h

end HodgeAtoms.Stack
