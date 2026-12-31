module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.slice_module_restriction_exact
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe u w w₁ w₂

/-- The canonical comparison between successive and direct restriction of
derived module complexes to a slice. -/
@[blueprint "derived_slice_module_restriction_comp"]
def derivedSliceModuleRestrictionComp
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    (O : Sheaf J RingCat.{u}) {U U' : C} (g : U' ⟶ U)
    [HasDerivedCategory.{w} (SheafOfModules.{u} O)]
    [HasDerivedCategory.{w₁} (SheafOfModules.{u} (O.over U))]
    [HasDerivedCategory.{w₂} (SheafOfModules.{u} (O.over U'))] :
    let r := SheafOfModules.overFunctor.{u} O U
    let s := SheafOfModules.overFunctor.{u} O U'
    let t := SheafOfModules.overMap.{u} O g
    letI := (sliceModuleRestriction_exact O U).1.1
    letI := (sliceModuleRestriction_exact O U).1.2
    letI := (sliceModuleRestriction_exact O U').1.1
    letI := (sliceModuleRestriction_exact O U').1.2
    letI := (sliceModuleRestriction_exact O U).2 g |>.1
    letI := (sliceModuleRestriction_exact O U).2 g |>.2
    letI : r.Additive := { map_add := by intros; rfl }
    letI : s.Additive := { map_add := by intros; rfl }
    letI : t.Additive := { map_add := by intros; rfl }
    r.mapDerivedCategory ⋙ t.mapDerivedCategory ≅ s.mapDerivedCategory := by
  dsimp only
  letI := (sliceModuleRestriction_exact O U).1.1
  letI := (sliceModuleRestriction_exact O U).1.2
  letI := (sliceModuleRestriction_exact O U').1.1
  letI := (sliceModuleRestriction_exact O U').1.2
  letI := (sliceModuleRestriction_exact O U).2 g |>.1
  letI := (sliceModuleRestriction_exact O U).2 g |>.2
  letI : (SheafOfModules.overFunctor.{u} O U).Additive := { map_add := by intros; rfl }
  letI : (SheafOfModules.overFunctor.{u} O U').Additive := { map_add := by intros; rfl }
  letI : (SheafOfModules.overMap.{u} O g).Additive := { map_add := by intros; rfl }
  refine Functor.mapDerivedCategoryCompIso _ _ ≪≫ ?_
  exact Localization.liftNatIso (DerivedCategory.Q (C := SheafOfModules.{u} O))
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) _ _ _ _
    (Functor.isoWhiskerRight
      (NatIso.mapHomologicalComplex (SheafOfModules.overFunctorMap O g) (ComplexShape.up ℤ))
      DerivedCategory.Q)

end HodgeAtoms.Stack
