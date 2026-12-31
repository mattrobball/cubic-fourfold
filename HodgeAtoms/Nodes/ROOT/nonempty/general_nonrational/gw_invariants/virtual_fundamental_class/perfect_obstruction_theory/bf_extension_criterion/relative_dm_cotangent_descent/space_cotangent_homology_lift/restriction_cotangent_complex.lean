module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.Cotangent.SheavesOfRings.CotangentComplex
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposModuleRestriction
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackModuleRestrictionSquare
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposCommRingImageAdjunction
import StacksFrontier.Cotangent.SheavesOfRings.InverseImageCotangentComplex
import StacksFrontier.Cotangent.SheavesOfRings.SquareFunctoriality

/-! # The cotangent complex restricts along an equivalence of sites

For an equivalence of sites, restriction of sheaves is the inverse image of a morphism of topoi, so
the cotangent complex of a map of sheaves of rings restricts to the cotangent complex of the
restricted map. -/

public section

namespace HodgeAtoms.Stack

open CategoryTheory Stacks.Sheaves.ToposPullback
open Stacks.CategoryTheory.Sheaf (targetModules cotangentComplex)

universe u

variable {C : Type u} [Category.{u} C] {D : Type (u + 1)} [Category.{u} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) (e : D ≌ C)
  [e.inverse.IsDenseSubsite J K]

/-- The morphism of topoi of an equivalence of sites whose inverse image is restriction. -/
private noncomputable def siteEquivTopos :
    Stacks.MorphismOfTopoi (Sheaf J (Type (u + 1))) (Sheaf K (Type (u + 1))) where
  pushforward := e.functor.sheafPushforwardContinuous (Type (u + 1)) K J
  inverseImage := e.inverse.sheafPushforwardContinuous (Type (u + 1)) J K
  adj := (Equivalence.sheafCongr K J e (Type (u + 1))).toAdjunction
  preservesFiniteLimits := inferInstance

variable {A B : Sheaf K CommRingCat.{u + 1}} (a : A ⟶ B)

/-- The restricted ring map and the inverse image ring map form a square with invertible sides. -/
private theorem restrictionCommRingIso_inv_square :
    (e.inverse.sheafPushforwardContinuous CommRingCat.{u + 1} J K).map a ≫
        (restrictionCommRingIso J K e.inverse B).inv =
      (restrictionCommRingIso J K e.inverse A).inv ≫
        pullbackCommRingSheafMap J (e.inverse.sheafPushforwardContinuous (Type (u + 1)) J K) a := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
  exact (restrictionCommRingIso_naturality J K e.inverse a).symm

/-- The cotangent complex of a map of sheaves of rings, restricted along an equivalence of sites,
is the cotangent complex of the restricted map. -/
theorem nonempty_restriction_cotangentComplex_iso :
    Nonempty (((restrictionModules J K e.inverse
        (Stacks.SheafOfModules.Tensor.ringSheaf B)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (cotangentComplex.{u + 1, u, u} K a) ≅
      cotangentComplex.{u, u, u + 1} J
        ((e.inverse.sheafPushforwardContinuous CommRingCat.{u + 1} J K).map a)) := by
  let R := Stacks.SheafOfModules.Tensor.ringSheaf B
  let φ := siteEquivTopos J K e
  let P := Stacks.CategoryTheory.Sheaf.inverseImageTargetModules.{u, u, u + 1, u + 1, u, u}
    J K φ (B := B)
  let αA : (e.inverse.sheafPushforwardContinuous CommRingCat.{u + 1} J K).obj A ⟶
      φ.inverseImageRing.obj A := (restrictionCommRingIso J K e.inverse A).inv
  let αB : (e.inverse.sheafPushforwardContinuous CommRingCat.{u + 1} J K).obj B ⟶
      φ.inverseImageRing.obj B := (restrictionCommRingIso J K e.inverse B).inv
  have hA : IsIso αA := inferInstanceAs (IsIso (restrictionCommRingIso J K e.inverse A).inv)
  have hB : IsIso αB := inferInstanceAs (IsIso (restrictionCommRingIso J K e.inverse B).inv)
  have hsq : (e.inverse.sheafPushforwardContinuous CommRingCat.{u + 1} J K).map a ≫ αB =
      αA ≫ φ.inverseImageRing.map a := restrictionCommRingIso_inv_square J K e a
  let Q := Stacks.CategoryTheory.Sheaf.squareRestrict.{u, u, u + 1} J αB
  have hP : P.Additive := Stacks.CategoryTheory.Sheaf.inverseImageTargetModules_additive J K φ
  have hQ : Q.Additive := inferInstance
  have hPQ : (P ⋙ Q).Additive := inferInstance
  let F : SheafOfModules.{u + 1} R ⥤ SheafOfModules.{u + 1}
      ((e.inverse.sheafPushforwardContinuous RingCat.{u + 1} J K).obj R) := P ⋙ Q
  have hF : F.Additive := hPQ
  have i₀ : restrictionModules J K e.inverse R ≅ F := restrictionModulesIso J K e.inverse R
  let i₁ := (NatIso.mapHomologicalComplex i₀ (ComplexShape.up ℤ)).app
    (cotangentComplex.{u + 1, u, u} K a)
  let i₂ := (Q.mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
    (Stacks.CategoryTheory.Sheaf.inverseImageCotangentComplexIso.{u, u, u + 1, u + 1, u, u}
      J K φ a)
  let i₃ := Stacks.CategoryTheory.Sheaf.squareCotangentComplexIso.{u, u, u + 1} (J := J) hsq
  exact ⟨i₁ ≪≫ i₂ ≪≫ i₃.symm⟩

end HodgeAtoms.Stack
