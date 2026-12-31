module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.good_truncation_arrow.functor_class
public section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms.Stack

universe u v w u' v' w'

/-- Transport a degree-one class through a derived square whose cochain
comparison is normalized by a natural isomorphism of exact functors. -/
theorem markedCycleSquare
    {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B] [Abelian B]
    [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} B]
    {F G : A ⥤ B} [F.Additive] [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (i : F ≅ G) (L : DerivedCategory A ⥤ DerivedCategory B) (a : L ≅ G.mapDerivedCategory)
    (K : CochainComplex A ℤ) (P : CochainComplex B ℤ)
    (c : L.obj (DerivedCategory.Q.obj K) ⟶
      DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
    (ha : a.hom.app (DerivedCategory.Q.obj K) = c ≫ DerivedCategory.Q.map
        ((NatTrans.mapHomologicalComplex i.hom (ComplexShape.up ℤ)).app K) ≫
          G.mapDerivedCategoryFactors.inv.app K)
    (w : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶ P)
    {X : DerivedCategory A} {Y : DerivedCategory B}
    (e : DerivedCategory.Q.obj K ⟶ X) (e' : DerivedCategory.Q.obj P ⟶ Y) (b : L.obj X ⟶ Y)
    (hb : L.map e ≫ b = c ≫ DerivedCategory.Q.map w ≫ e')
    {M : A} {N : B} (x : M ⟶ K.X 1) (z : N ⟶ P.X 1)
    (hx : x ≫ K.d 1 2 = 0) (hz : z ≫ P.d 1 2 = 0)
    (m : F.obj M ⟶ N) (hm : F.map x ≫ w.f 1 = m ≫ z) :
    i.hom.app M ≫ G.map (derivedCycleClass K x hx ≫ (DerivedCategory.homologyFunctor A 1).map e) ≫
      (G.mapDerivedCategoryCompHomologyFunctorIso 1).inv.app X ≫
        (DerivedCategory.homologyFunctor B 1).map (a.inv.app X ≫ b) =
      m ≫ derivedCycleClass P z hz ≫ (DerivedCategory.homologyFunctor B 1).map e' := by
  let j := (NatIso.mapHomologicalComplex i (ComplexShape.up ℤ)).app K
  have h : G.mapDerivedCategoryFactors.inv.app K ≫ G.mapDerivedCategory.map e ≫
      a.inv.app X ≫ b = DerivedCategory.Q.map (j.inv ≫ w) ≫ e' := by
    apply (cancel_epi (a.hom.app (DerivedCategory.Q.obj K) ≫ G.mapDerivedCategoryFactors.hom.app K)).mp
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id_app_assoc, ← a.hom.naturality_assoc,
      Iso.hom_inv_id_app_assoc, hb]
    rw [ha, Category.assoc, Category.assoc, Iso.inv_hom_id_app_assoc]
    change _ = c ≫ DerivedCategory.Q.map j.hom ≫ DerivedCategory.Q.map (j.inv ≫ w) ≫ e'
    rw [← Category.assoc (DerivedCategory.Q.map j.hom), ← DerivedCategory.Q.map_comp,
      j.hom_inv_id_assoc]
  have hw : G.map x ≫ (j.inv ≫ w).f 1 = i.inv.app M ≫ m ≫ z := by
    change G.map x ≫ i.inv.app (K.X 1) ≫ w.f 1 = _
    rw [i.inv.naturality_assoc, hm]
  have hc := derivedCycleClass_map (j.inv ≫ w) (G.map x) (map_cycle_d G K x hx)
    (y := (i.inv.app M ≫ m) ≫ z) (by rw [Category.assoc, hz, comp_zero])
    (hw.trans (Category.assoc _ _ _).symm)
  rw [← comp_derivedCycleClass P _ z hz] at hc
  rw [← derivedCycleClass_functor_rep G K e x hx, Category.assoc, Category.assoc,
    Iso.hom_inv_id_app_assoc, ← CategoryTheory.Functor.map_comp, Category.assoc, h,
    CategoryTheory.Functor.map_comp, ← Category.assoc (derivedCycleClass _ _ _), hc]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]

end HodgeAtoms.Stack
