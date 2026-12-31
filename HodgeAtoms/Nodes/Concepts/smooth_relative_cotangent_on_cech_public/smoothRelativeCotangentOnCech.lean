module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cech_cotangent_cochain_split
public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothAtlasSplitPair
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "SchemeMap" k:arg =>
  HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)




/-- On the total étale site of an atlas of B, take the cotangent complex of the
map of Čech nerves and correct it by the relative atlas differentials. -/
@[blueprint "smooth_relative_cotangent_on_cech"]
def smoothRelativeCotangentOnCech {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf
      (SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech B hB aB))))] :
    CochainComplex (SheafOfModules.{u + 1} (ringCatSheaf
      (SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech B hB aB)))) ℤ :=
  let D := smoothAtlasSplitPair h hB hS aS aB k comm
  cechCotangentCochainSplit (smoothAtlasCechMap h hB hS aS aB k comm)
    D.p₁ D.p₂ D.d D.hd₁ D.hd₂ D.ht

/-- The projection from the corrected complex on the Čech site of `B` to the cotangent
complex of the map of Čech nerves. -/
def smoothRelativeCotangentOnCech.toCotangent {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf
      (SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech B hB aB))))] :
    smoothRelativeCotangentOnCech h hB hS aS aB k comm ⟶
      cotangentCochainComplexOfSheafMap.{u + 1}
        (SimplicialSpaceEtaleSite.ringedToposMorphism
          (smoothAtlasCechMap h hB hS aS aB k comm)
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism _)).structureMap :=
  let D := smoothAtlasSplitPair h hB hS aS aB k comm
  cechCotangentCochainSplit.toCotangent (smoothAtlasCechMap h hB hS aS aB k comm)
    D.p₁ D.p₂ D.d D.hd₁ D.hd₂ D.ht

end HodgeAtoms.Stack
