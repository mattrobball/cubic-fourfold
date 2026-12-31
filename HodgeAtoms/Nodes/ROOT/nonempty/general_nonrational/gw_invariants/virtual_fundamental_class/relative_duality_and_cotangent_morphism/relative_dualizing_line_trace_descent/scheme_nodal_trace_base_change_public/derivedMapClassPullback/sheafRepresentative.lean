module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.derivedMapClassPullback.representative

public section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms
universe w v v' t t'

/-- A cohomology representative pulls back by the derived functor and the coefficient maps. -/
theorem sheafPullback_singleRepresentative
    {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {D : Type*} [Category* D] {K : GrothendieckTopology D}
    [HasSheafify J AddCommGrpCat.{w}] [HasSheafify K AddCommGrpCat.{w}]
    [HasExt.{v} (Sheaf J AddCommGrpCat.{w})] [HasExt.{v'} (Sheaf K AddCommGrpCat.{w})]
    [HasDerivedCategory.{t} (Sheaf J AddCommGrpCat.{w})]
    [HasDerivedCategory.{t'} (Sheaf K AddCommGrpCat.{w})]
    (pb : Sheaf J AddCommGrpCat.{w} ⥤ Sheaf K AddCommGrpCat.{w})
    [pb.Additive] [PreservesFiniteLimits pb] [PreservesFiniteColimits pb]
    (c0 : (constantSheaf K AddCommGrpCat.{w}).obj (AddCommGrpCat.of (ULift ℤ)) ⟶
      pb.obj ((constantSheaf J AddCommGrpCat.{w}).obj (AddCommGrpCat.of (ULift ℤ))))
    {T : Sheaf J AddCommGrpCat.{w}} {V T' : Sheaf K AddCommGrpCat.{w}}
    (f : pb.obj T ⟶ V) (g : V ⟶ T') {n : ℕ} (c : Sheaf.H T n)
    (y : (DerivedCategory.singleFunctor _ 0).obj
        ((constantSheaf J AddCommGrpCat.{w}).obj (AddCommGrpCat.of (ULift ℤ))) ⟶
      (DerivedCategory.singleFunctor _ (-(n : ℤ))).obj T)
    (hy : y ≫ ((DerivedCategory.singleFunctors _).shiftIso (n : ℤ) (-(n : ℤ)) 0
      (add_neg_cancel _)).inv.app T = Abelian.Ext.hom c) :
    Abelian.Ext.hom (Sheaf.H.map g n (Sheaf.H.map f n (Sheaf.H.pullback pb c0 T n c))) =
      (DerivedCategory.singleFunctor _ 0).map c0 ≫ (pb.mapDerivedCategorySingleFunctor 0).inv.app _ ≫
        pb.mapDerivedCategory.map y ≫ (pb.mapDerivedCategorySingleFunctor (-(n : ℤ))).hom.app T ≫
        (DerivedCategory.singleFunctor _ (-(n : ℤ))).map (f ≫ g) ≫
        ((DerivedCategory.singleFunctors _).shiftIso (n : ℤ) (-(n : ℤ)) 0
          (add_neg_cancel _)).inv.app T' := by
  rw [← Sheaf.H.map_comp_apply, Sheaf.H.pullback_apply, Sheaf.H.map_apply]
  exact mapExactFunctor_singleRepresentative pb c0 (f ≫ g) c y hy

end HodgeAtoms
