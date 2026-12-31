module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.ObjectProperty.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeFlatCochain

universe u

/-- The native cochain tensor and the exact flat-term K-flat property over a ringed site. -/
structure SourceTensorData {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) where
  /-- The native monoidal structure on integer-indexed cochain complexes of `R`-modules. -/
  monoidal : MonoidalCategory
    (CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)
  /-- This field is the native total tensor. -/
  monoidal_native : monoidal =
    HomologicalComplex.monoidalCategory
      (SheafOfModules.{u} (ringCatSheaf R)) (ComplexShape.up ℤ)
  /-- The flat-term K-flat subcategory, with membership fixed to the defining predicate. -/
  flatKFlat : ObjectProperty
    (CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)
  flatKFlat_exact : flatKFlat = fun K =>
    CochainComplex.IsKFlat K ∧ ∀ n, Flat R (K.X n)

end HodgeAtoms.SchemeFlatCochain
