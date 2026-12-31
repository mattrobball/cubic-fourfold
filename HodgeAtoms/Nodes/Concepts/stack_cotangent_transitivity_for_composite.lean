module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Triangulated.Basic
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_canonical
public import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map

@[expose] public noncomputable section

open CategoryTheory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

/-- The cotangent-transitivity construction for the composite `g ≫ h`. The object `pullback`
is the corrected smooth-atlas model of `Lg^*L_{B/S}`. The arrows `first : Lg^*L_{B/S} → L_{M/S}`,
the change of base `L_{M/S} → L_{M/B}` and `transitivity : L_{M/B} → Lg^*L_{B/S}[1]` are the
canonical ones, and the twice-rotated triangle they form is distinguished. -/
@[blueprint "stack_cotangent_transitivity_for_composite"]
structure StackCotangentTransitivityForComposite
    {X B S : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X B) (h : StackInGroupoids.Hom B S)
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
    (pG : RelativeDmCotangentPresentation g)
    (pF : RelativeDmCotangentPresentation (g.vcomp h)) where
  chartComparison : RelativeDmCotangentPresentationMap
    (X := X) (S := S) (X' := X) (S' := B) pF pG (𝟙 X.toSchPseudofunctor) h
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (g.vcomp h))
  atlasLift : IsSmoothAtlasLift h pF.base pG.base chartComparison.baseMap
    chartComparison.baseComm
  pullback : DerivedCategory (SheafOfModules.{u + 1}
    (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
  pullback_eq : pullback = smoothRelativeCotangentPullbackToDm g h hX hB hS pG pF.base
    chartComparison.baseMap chartComparison.baseComm atlasLift
  first : pullback ⟶ pF.cotangentObject hX hS
  transitivity : pG.cotangentObject hX hB ⟶ pullback⟦(1 : ℤ)⟧
  middle : pullback⟦(1 : ℤ)⟧ ⟶ (pF.cotangentObject hX hS)⟦(1 : ℤ)⟧
  middle_eq : middle = -((shiftFunctor _ (1 : ℤ)).map first)
  boundary : (pF.cotangentObject hX hS)⟦(1 : ℤ)⟧ ⟶ (pG.cotangentObject hX hB)⟦(1 : ℤ)⟧
  boundary_eq : boundary = -((shiftFunctor _ (1 : ℤ)).map
    (relativeDmCotangentChangeBaseMap h _ chartComparison hX hB hS))
  canonical : IsCanonicalCotangentTransitivity hX hB hS pG pF chartComparison atlasLift
    (eqToHom pullback_eq.symm ≫ first)
    (transitivity ≫ (shiftFunctor _ (1 : ℤ)).map (eqToHom pullback_eq))
  distinguished : CategoryTheory.Pretriangulated.Triangle.mk transitivity middle boundary ∈
    distTriang _

end HodgeAtoms.Stack
