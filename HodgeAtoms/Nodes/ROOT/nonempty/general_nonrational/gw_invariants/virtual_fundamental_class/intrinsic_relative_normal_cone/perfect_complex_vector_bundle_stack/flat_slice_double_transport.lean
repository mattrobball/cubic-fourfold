module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.slice_module_restriction_exact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor_map_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.derived_two_term_restriction_iso
public import StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.IntoAKInjectiveComplexOpenNaturality
import StacksFrontier.AlgebraicGeometry.Sites.OverMapComp
import StacksFrontier.RingTheory.Dualizing.MapDerivedCategory

public section

open CategoryTheory Opposite
open CategoryTheory.Limits

namespace HodgeAtoms

universe u

/-- A two-term model of a restriction to the slice over `A`, given as the restriction
of an arrow over `B` along an isomorphism `A ≅ B`, is a two-term model over `B`. -/
@[blueprint "flat_slice_double_transport"]
theorem overFunctor_double_transport
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u})
    {A B : C} (γ : A ≅ B)
    [(SheafOfModules.overFunctor.{u} R A).Additive]
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{u} R A)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{u} R A)]
    [(SheafOfModules.overFunctor.{u} R B).Additive]
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{u} R B)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{u} R B)]
    [HasDerivedCategory.{u} (SheafOfModules.{u} R)]
    [HasDerivedCategory.{u} (SheafOfModules.{u} (R.over A))]
    [HasDerivedCategory.{u} (SheafOfModules.{u} (R.over B))]
    (Z : DerivedCategory.{u} (SheafOfModules.{u} R))
    {M N : SheafOfModules.{u} (R.over B)} (f : M ⟶ N)
    (h : (SheafOfModules.overFunctor.{u} R A).mapDerivedCategory.obj Z ≅
      DerivedCategory.Q.obj
        (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1)
          ((SheafOfModules.overMap R γ.hom).map f) (by decide))) :
    Nonempty ((SheafOfModules.overFunctor.{u} R B).mapDerivedCategory.obj Z ≅
      DerivedCategory.Q.obj
        (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1) f
          (by decide))) := by
  haveI : PreservesFiniteLimits (SheafOfModules.overMap.{u} R γ.inv) :=
    ((Stack.sliceModuleRestriction_exact R A).2 γ.inv).1
  haveI : PreservesFiniteColimits (SheafOfModules.overMap.{u} R γ.inv) :=
    ((Stack.sliceModuleRestriction_exact R A).2 γ.inv).2
  haveI : (SheafOfModules.overMap.{u} R γ.inv).Additive := { map_add := by intros; rfl }
  have harrγ : Arrow.mk f ≅
      (SheafOfModules.overMap.{u} R γ.inv).mapArrow.obj
        (Arrow.mk ((SheafOfModules.overMap.{u} R γ.hom).map f)) := by
    have hcompIso' : (SheafOfModules.overMap.{u} R γ.hom ⋙ SheafOfModules.overMap.{u} R γ.inv) ≅
        𝟭 (SheafOfModules.{u} (R.over B)) :=
      Stacks.SheafOfModules.overMapCompIso R γ.hom γ.inv ≪≫
        Stacks.SheafOfModules.overMapCongrIso R γ.inv_hom_id ≪≫
        Stacks.SheafOfModules.overMapIdIso R B
    exact Arrow.isoMk (hcompIso'.app _).symm (hcompIso'.app _).symm
      (hcompIso'.inv.naturality f).symm
  have hcomp : (SheafOfModules.overFunctor.{u} R B).mapDerivedCategory.obj Z ≅
      (SheafOfModules.overMap.{u} R γ.inv).mapDerivedCategory.obj
        ((SheafOfModules.overFunctor.{u} R A).mapDerivedCategory.obj Z) :=
  by
    let K := DerivedCategory.Q.objPreimage Z
    let eK : DerivedCategory.Q.obj K ≅ Z := DerivedCategory.Q.objObjPreimageIso Z
    have e : SheafOfModules.overFunctor.{u} R B ≅
        SheafOfModules.overFunctor.{u} R A ⋙ SheafOfModules.overMap.{u} R γ.inv :=
      NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by cat_disch)
    exact (SheafOfModules.overFunctor.{u} R B).mapDerivedCategory.mapIso eK.symm ≪≫
      (SheafOfModules.overFunctor.{u} R B).mapDerivedCategoryFactors.app K ≪≫
      DerivedCategory.Q.mapIso ((NatIso.mapHomologicalComplex e (ComplexShape.up ℤ)).app K) ≪≫
      ((SheafOfModules.overMap.{u} R γ.inv).mapDerivedCategoryFactors.app
        (((SheafOfModules.overFunctor.{u} R A).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)).symm ≪≫
      (SheafOfModules.overMap.{u} R γ.inv).mapDerivedCategory.mapIso
        (((SheafOfModules.overFunctor.{u} R A).mapDerivedCategoryFactors.app K).symm ≪≫
          (SheafOfModules.overFunctor.{u} R A).mapDerivedCategory.mapIso eK)
  exact ⟨hcomp ≪≫ (SheafOfModules.overMap.{u} R γ.inv).mapDerivedCategory.mapIso h ≪≫
    (derivedTwoTermRestrictionIso (SheafOfModules.overMap.{u} R γ.inv) 0 harrγ).symm⟩

end HodgeAtoms
