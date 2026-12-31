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






/-- Tensoring a quasi-isomorphism between K-flat complexes with any complex is a
quasi-isomorphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions.tensor_quasi_iso"]
theorem FlatKResolution.tensor_quasi_iso
    {P Q : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ} (f : P ⟶ Q) [QuasiIso f]
    (hP : CochainComplex.IsKFlat P) (hQ : CochainComplex.IsKFlat Q)
    (G : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) :
    haveI : HasTensor P G := by
      intro j
      infer_instance
    haveI : HasTensor Q G := by
      intro j
      infer_instance
    QuasiIso (HomologicalComplex.tensorHom f (𝟙 G)) := by
  have : P.IsKFlat := hP
  have : Q.IsKFlat := hQ
  obtain ⟨S, π, hπ, _, hS⟩ :=
    CochainComplex.exists_quasiIso_isKFlat_sheafOfModules (R := R) G
  have : QuasiIso π := hπ
  have : S.IsKFlat := hS
  have h : HomologicalComplex.tensorHom (𝟙 P) π ≫ HomologicalComplex.tensorHom f (𝟙 G) =
      HomologicalComplex.tensorHom f (𝟙 S) ≫ HomologicalComplex.tensorHom (𝟙 Q) π := by
    simp [HomologicalComplex.tensorHom, ← mapBifunctorMap_comp]
  apply (quasiIso_iff_comp_left (HomologicalComplex.tensorHom (𝟙 P) π)
    (HomologicalComplex.tensorHom f (𝟙 G))).1
  rw [h]
  have : QuasiIso (HomologicalComplex.tensorHom f (𝟙 S)) :=
    CochainComplex.quasiIso_tensorHom_of_isKFlat_left f (𝟙 S)
  infer_instance
