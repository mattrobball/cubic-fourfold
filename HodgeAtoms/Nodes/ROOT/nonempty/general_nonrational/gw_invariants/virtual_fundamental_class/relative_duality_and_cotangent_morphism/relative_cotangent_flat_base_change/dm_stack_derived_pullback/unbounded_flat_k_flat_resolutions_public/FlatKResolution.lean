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


/-- A flat K-flat resolution of `K`: a cochain complex `P` of sheaves of `R`-modules,
a termwise epimorphic quasi-isomorphism `P ⟶ K`, a proof that `P` is K-flat, and a proof
that every term of `P` is flat. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions"]
structure FlatKResolution (K : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) where
  P : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ
  toK : P ⟶ K
  termwise_epi : ∀ n, Epi (toK.f n)
  quasi_iso : QuasiIso toK
  kFlat : CochainComplex.IsKFlat P
  flat_terms : ∀ n, Flat R (P.X n)




