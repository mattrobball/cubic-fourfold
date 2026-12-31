module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.Cotangent.SheavesOfRings.CotangentComplexULift
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DenseSubsiteModules
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposModuleRestriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.space_cotangent_homology_lift.restriction_cotangent_complex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.space_cotangent_homology_lift.restriction_universe_lift

/-! # Homology sheaves of cotangent complexes under restriction and universe lift -/

public section

namespace HodgeAtoms.Stack

open CategoryTheory Stacks.Sheaves.ToposPullback
open Stacks.CategoryTheory.Sheaf (cotangentComplex liftTargetModules)

universe u

/-- An additive functor which preserves homology commutes with the homology of a complex. -/
theorem nonempty_mapHomologicalComplex_homology_iso {A B : Type*} [Category A] [Category B]
    [Preadditive A] [Preadditive B] [CategoryWithHomology A] [CategoryWithHomology B]
    (F : A ⥤ B) [F.Additive] [F.PreservesHomology] (K : CochainComplex A ℤ) (i : ℤ) :
    Nonempty (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homology i ≅
      F.obj (K.homology i)) :=
  ⟨(K.sc i).mapHomologyIso F⟩

variable {C : Type u} [Category.{u} C] {D : Type (u + 1)} [Category.{u} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) (e : D ≌ C)
  [e.inverse.IsDenseSubsite J K]

/-- Restriction of sheaves of modules along an equivalence of sites is an equivalence. -/
theorem restrictionModules_isEquivalence (R : Sheaf K RingCat.{u + 1}) :
    (restrictionModules J K e.inverse R).IsEquivalence :=
  inferInstanceAs (Stacks.DenseSubsiteModules.moduleRestriction J K e.inverse R).IsEquivalence

/-- For a map `a` of sheaves of rings and an equivalence of sites, the homology sheaves of the
cotangent complex of the universe lift of `a` restrict to the universe lifts of the homology sheaves
of the cotangent complex of the restriction of `a`. -/
theorem nonempty_restriction_cotangentComplex_homology_iso
    [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {A B : Sheaf K CommRingCat.{u}} (a : A ⟶ B) (i : ℤ) :
    Nonempty ((restrictionModules J K e.inverse (Stacks.SheafOfModules.Tensor.ringSheaf
        ((sheafCompose K
          Stacks.AlgebraicGeometry.SheafOfModules.commRingCatULift.{u, u + 1}).obj B))).obj
        ((cotangentComplex.{u + 1, u, u} K ((sheafCompose K
          Stacks.AlgebraicGeometry.SheafOfModules.commRingCatULift.{u, u + 1}).map a)).homology i) ≅
      (liftTargetModules.{u, u, u, u + 1} J
        ((e.inverse.sheafPushforwardContinuous CommRingCat.{u} J K).obj B)).obj
        ((cotangentComplex.{u, u, u} J
          ((e.inverse.sheafPushforwardContinuous CommRingCat.{u} J K).map a)).homology i)) := by
  have := Stacks.CategoryTheory.Sheaf.hasSheafifyAddCommGrpCat.{u, u, u + 1} J
  have := Stacks.CategoryTheory.Sheaf.wEqualsLocallyBijectiveAddCommGrpCat.{u, u, u + 1} J
  let R := Stacks.SheafOfModules.Tensor.ringSheaf
    ((sheafCompose K Stacks.AlgebraicGeometry.SheafOfModules.commRingCatULift.{u, u + 1}).obj B)
  let r := restrictionModules J K e.inverse R
  have hr : r.IsEquivalence := restrictionModules_isEquivalence J K e R
  let l := liftTargetModules.{u, u, u, u + 1} J
    ((e.inverse.sheafPushforwardContinuous CommRingCat.{u} J K).obj B)
  have hl : l.PreservesHomology := liftTargetModules_preservesHomology J _
  obtain ⟨h₁⟩ := nonempty_mapHomologicalComplex_homology_iso r
    (cotangentComplex.{u + 1, u, u} K ((sheafCompose K
      Stacks.AlgebraicGeometry.SheafOfModules.commRingCatULift.{u, u + 1}).map a)) i
  obtain ⟨h₂⟩ := nonempty_restriction_cotangentComplex_iso J K e ((sheafCompose K
      Stacks.AlgebraicGeometry.SheafOfModules.commRingCatULift.{u, u + 1}).map a)
  let h₃ := Stacks.CategoryTheory.Sheaf.cotangentComplexULiftIso.{u, u, u, u + 1} J
    ((e.inverse.sheafPushforwardContinuous CommRingCat.{u} J K).map a)
  obtain ⟨h₄⟩ := nonempty_mapHomologicalComplex_homology_iso l
    (cotangentComplex.{u, u, u} J
      ((e.inverse.sheafPushforwardContinuous CommRingCat.{u} J K).map a)) i
  let H := HomologicalComplex.homologyFunctor (SheafOfModules.{u + 1}
    ((e.inverse.sheafPushforwardContinuous RingCat.{u + 1} J K).obj R)) (ComplexShape.up ℤ) i
  exact ⟨h₁.symm ≪≫ H.mapIso (h₂ ≪≫ h₃.symm) ≪≫ h₄⟩

end HodgeAtoms.Stack
