module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.slice_module_restriction_exact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor_map_complex
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import TauCeti.CategoryTheory.Sites.Over.Abelian
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ModuleLiftOverPullback
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardExact
import StacksFrontier.AlgebraicGeometry.Sites.OverMapComp
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LowerShriekForgetLocalized
import StacksFrontier.RingTheory.Dualizing.MapDerivedCategory
import StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentSiteEquivalenceOfUniv

public section

open CategoryTheory Opposite
open CategoryTheory.Limits

namespace HodgeAtoms

universe u w₁ w₂

/-- A two-term model of the restriction to a slice of a derived module object gives the
two-term model of the restriction of any abelian-sheaf representative of it. -/
@[blueprint "flat_slice_double_to_abelian"]
theorem overPullback_double_of_overFunctor_double
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u}) (Y : C)
    [(SheafOfModules.overFunctor.{u} R Y).Additive]
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{u} R Y)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{u} R Y)]
    [HasDerivedCategory.{u} (SheafOfModules.{u} R)]
    [HasDerivedCategory.{u} (SheafOfModules.{u} (R.over Y))]
    [HasDerivedCategory.{w₁} (Sheaf J AddCommGrpCat.{u})]
    [HasDerivedCategory.{w₂} (Sheaf (J.over Y) AddCommGrpCat.{u})]
    (Z : DerivedCategory.{u} (SheafOfModules.{u} R))
    (Krep : CochainComplex (Sheaf J AddCommGrpCat.{u}) ℤ)
    (hKrep : DerivedCategory.Q.obj Krep ≅ (SheafOfModules.toSheaf R).mapDerivedCategory.obj Z)
    {M N : SheafOfModules.{u} (R.over Y)} (f : M ⟶ N)
    (h : (SheafOfModules.overFunctor.{u} R Y).mapDerivedCategory.obj Z ≅
      DerivedCategory.Q.obj
        (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1) f
          (by decide))) :
    Nonempty (DerivedCategory.Q.obj
        (((J.overPullback AddCommGrpCat.{u} Y).mapHomologicalComplex (ComplexShape.up ℤ)).obj Krep) ≅
      DerivedCategory.Q.obj
        (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1)
          ((SheafOfModules.toSheaf (R.over Y)).map f) (by decide))) := by
  have hun : (SheafOfModules.overFunctor.{u} R Y) ⋙ (SheafOfModules.toSheaf (R.over Y)) =
      (SheafOfModules.toSheaf R) ⋙ (J.overPullback AddCommGrpCat.{u} Y) :=
    (Stacks.SheafOfModules.toSheaf_comp_sheafPushforwardContinuous (J.over Y) J (Over.forget Y) R).symm
  have key : ∀ (F G : SheafOfModules.{u} R ⥤ Sheaf (J.over Y) AddCommGrpCat.{u})
      [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
      [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G],
      F = G → Nonempty (F.mapDerivedCategory.obj Z ≅ G.mapDerivedCategory.obj Z) := by
    intro F G _ _ _ _ _ _ e
    subst e
    exact ⟨Iso.refl _⟩
  haveI : PreservesFiniteLimits
      (SheafOfModules.overFunctor.{u} R Y ⋙ SheafOfModules.toSheaf (R.over Y)) :=
    comp_preservesFiniteLimits _ _
  haveI : PreservesFiniteColimits
      (SheafOfModules.overFunctor.{u} R Y ⋙ SheafOfModules.toSheaf (R.over Y)) :=
    comp_preservesFiniteColimits _ _
  haveI : PreservesFiniteLimits
      (SheafOfModules.toSheaf R ⋙ J.overPullback AddCommGrpCat.{u} Y) :=
    comp_preservesFiniteLimits _ _
  haveI : PreservesFiniteColimits
      (SheafOfModules.toSheaf R ⋙ J.overPullback AddCommGrpCat.{u} Y) :=
    comp_preservesFiniteColimits _ _
  have hcomm : (SheafOfModules.toSheaf (R.over Y)).mapDerivedCategory.obj
        ((SheafOfModules.overFunctor.{u} R Y).mapDerivedCategory.obj Z) ≅
      (J.overPullback AddCommGrpCat.{u} Y).mapDerivedCategory.obj
        ((SheafOfModules.toSheaf R).mapDerivedCategory.obj Z) :=
    ((Stacks.Dualizing.mapDerivedCategoryComp (SheafOfModules.overFunctor.{u} R Y)
        (SheafOfModules.toSheaf (R.over Y))).app Z).symm ≪≫
      (key _ _ hun).some ≪≫
      (Stacks.Dualizing.mapDerivedCategoryComp (SheafOfModules.toSheaf R)
        (J.overPullback AddCommGrpCat.{u} Y)).app Z
  exact ⟨((J.overPullback AddCommGrpCat.{u} Y).mapDerivedCategoryFactors.app Krep).symm ≪≫
    (J.overPullback AddCommGrpCat.{u} Y).mapDerivedCategory.mapIso hKrep ≪≫ hcomm.symm ≪≫
    (SheafOfModules.toSheaf (R.over Y)).mapDerivedCategory.mapIso h ≪≫
    (SheafOfModules.toSheaf (R.over Y)).mapDerivedCategoryFactors.app _ ≪≫
    DerivedCategory.Q.mapIso
      ((cochainDoubleFunctor_mapComplex (SheafOfModules.toSheaf (R.over Y)) 0).choose.symm.app
        (Arrow.mk f))⟩

end HodgeAtoms
