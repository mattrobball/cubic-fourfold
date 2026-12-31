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

/-- `F` is flat when `F ⊗_R -` is an exact functor on sheaves of `R`-modules.
Left tensor is the sheafified sectionwise tensor of
`SheafOfModules.tensorUnderlyingIso`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions.flat"]
def Flat (F : SheafOfModules.{u} (ringCatSheaf R)) : Prop :=
  exactFunctor (SheafOfModules.{u} (ringCatSheaf R)) (SheafOfModules.{u} (ringCatSheaf R))
    (tensorLeft F)





