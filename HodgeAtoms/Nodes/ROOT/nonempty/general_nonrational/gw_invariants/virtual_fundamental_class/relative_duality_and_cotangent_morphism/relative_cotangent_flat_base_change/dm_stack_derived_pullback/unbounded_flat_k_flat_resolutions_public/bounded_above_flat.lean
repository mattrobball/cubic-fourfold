module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import TauCeti.Algebra.Homology.Monoidal.KFlat.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
import Mathlib.CategoryTheory.Triangulated.LocalizingSubcategory
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
import TauCeti.Algebra.Homology.Monoidal.KFlat.Tensor
import TauCeti.Algebra.Homology.HomotopyCofiber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions

/-!
# Flat and K-flat resolutions of unbounded complexes of module sheaves

`Flat` is exactness of left tensor. TauCeti's `CochainComplex.IsKFlat` means that the
direct-sum total tensor with any acyclic complex is acyclic. `FlatKResolution` packages a termwise epimorphic
quasi-isomorphism from a K-flat complex with flat terms. The tensor product is Tau Ceti's
sheafified tensor on `SheafOfModules`, identified with the sectionwise tensor by
`SheafOfModules.tensorUnderlyingIso`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (R : Sheaf J CommRingCat.{u})




/-- A bounded-above complex of flat module sheaves is K-flat. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions.bounded_above_flat"]
theorem FlatKResolution.bounded_above_flat
    (P : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) (n : ℤ)
    (hBound : ∀ i, n < i → IsZero (P.X i))
    (hFlat : ∀ i, Flat R (P.X i)) :
    CochainComplex.IsKFlat P := by
  -- TauCeti's `isKFlat_of_boundedAbove_flat`: a strictly bounded-above complex of flat
  -- objects is K-flat once sequential colimits are exact and commute with tensor.
  let Mod := SheafOfModules.{u} (ringCatSheaf R)
  have : HasFilteredColimitsOfSize.{0, 0} Mod :=
    hasFilteredColimitsOfSize_shrink.{0, 0, u, u}
  have : AB5OfSize.{0, 0} Mod := AB5OfSize_shrink.{0, 0, u, u} Mod
  have : P.IsStrictlyLE n := (CochainComplex.isStrictlyLE_iff P n).2 hBound
  have : ∀ i, PreservesFiniteLimits (tensorLeft (P.X i)) := fun i => (hFlat i).1
  exact CochainComplex.isKFlat_of_boundedAbove_flat P n


