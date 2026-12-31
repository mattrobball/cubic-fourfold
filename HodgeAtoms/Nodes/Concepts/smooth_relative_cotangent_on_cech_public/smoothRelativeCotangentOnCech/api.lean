module

public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothRelativeCotangentOnCech
import all HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothRelativeCotangentOnCech

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "SchemeMap" k:arg =>
  HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

/-- Definitional unfolding of `smoothRelativeCotangentOnCech` into `cechCotangentCochainSplit`
applied to `smoothAtlasCechMap` and `smoothAtlasSplitPair`. -/
theorem smoothRelativeCotangentOnCech_eq {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf
      (SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech B hB aB))))] :
    smoothRelativeCotangentOnCech h hB hS aS aB k comm =
      let D := smoothAtlasSplitPair h hB hS aS aB k comm
      cechCotangentCochainSplit (smoothAtlasCechMap h hB hS aS aB k comm)
        D.p₁ D.p₂ D.d D.hd₁ D.hd₂ D.ht := by
  rfl

end HodgeAtoms.Stack
