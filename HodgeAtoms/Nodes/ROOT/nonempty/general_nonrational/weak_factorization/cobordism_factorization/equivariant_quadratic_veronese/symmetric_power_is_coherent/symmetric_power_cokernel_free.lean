module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.SymmetricPower.Basic
import StacksFrontier.CategoryTheory.Sites.Modules.Colimits
import StacksFrontier.AlgebraicGeometry.SymmetricSituation.PowerExact
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.AlgebraBundleStalk
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FreeTensorFree
import StacksFrontier.Topology.Sheaves.Cohomology.Torsors.GeneratorsOfARankOneModule

public section

open CategoryTheory Limits

namespace HodgeAtoms

universe u₁ v₁ u

/-- The sectionwise symmetric power of a presheaf of modules is, degreewise, the Stacks
sectionwise symmetric power: both have for sections the same power of the range of the
generator inclusion in the symmetric algebra, and the restriction maps agree. -/
private noncomputable def presheafSymmetricPowerIsoSymPowInt {C : Type u₁} [Category.{v₁} C]
    {J : GrothendieckTopology C} (R : Sheaf J CommRingCat.{u}) (n : ℕ)
    (P : PresheafOfModulesOfCommRing.{u} R.obj) :
    (PresheafOfModulesOfCommRing.symmetricPower (R := R.obj) n).obj P ≅
      Stacks.PresheafOfModules.symPowInt (O := R.obj) (n : ℤ) P := by
  refine PresheafOfModules.isoMk (fun X => Iso.refl _) ?_
  intro X Y f
  ext U
  show ((PresheafOfModulesOfCommRing.symmetricPower n).obj P).map f U =
    (Stacks.PresheafOfModules.symPowInt (O := R.obj) (n : ℤ) P).map f U
  apply Subtype.ext
  erw [PresheafOfModulesOfCommRing.coe_symmetricPower_obj_map_apply]
  change SymmetricAlgebra.mapₛₗ _ U.val =
    Stacks.PresheafOfModules.symPowIntVal ((Stacks.PresheafOfModules.symPowInt (O := R.obj) (n : ℤ) P).map f U)
  erw [Stacks.PresheafOfModules.symPowIntVal_map]
  unfold Stacks.PresheafOfModules.symPowIntVal
  refine RingHom.congr_fun (Stacks.SymmetricAlgebra.ringHom_ext ?_ ?_) U.val
  · intro r
    erw [SymmetricAlgebra.mapₛₗ_algebraMap, Stacks.SymmetricAlgebra.mapₛₗ_algebraMap]
    rfl
  · intro x
    erw [SymmetricAlgebra.mapₛₗ_ι, Stacks.SymmetricAlgebra.mapₛₗ_ι]
    rfl

/-- The symmetric powers of the cokernel of a morphism between finite free sheaves of modules
are again cokernels of morphisms between finite free sheaves of modules. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.symmetric_power_is_coherent.symmetric_power_cokernel_free"]
theorem symmetricPower_cokernel_free {C : Type u₁} [Category.{v₁} C]
    {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) {I K : Type u} [Finite I] [Finite K]
    (φ : SheafOfModules.free (R := TauCeti.SheafOfModules.ringCatSheaf R) K ⟶
      SheafOfModules.free I) (n : ℕ) :
    ∃ (I' K' : Type u) (_ : Finite I') (_ : Finite K')
      (ψ : SheafOfModules.free (R := TauCeti.SheafOfModules.ringCatSheaf R) K' ⟶
        SheafOfModules.free I'),
      Nonempty ((SheafOfModules.symmetricPower R n).obj (cokernel φ) ≅ cokernel ψ) := by
  classical
  letI : HasSheafify J AddCommGrpCat.{u} :=
    Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  cases n with
  | zero =>
    refine ⟨PUnit.{u + 1}, PUnit.{u + 1}, inferInstance, inferInstance, 0, ⟨?_⟩⟩
    exact ((SheafOfModules.symmetricPowerZeroIso R).app (cokernel φ)) ≪≫
      (Stacks.Cohomology.Generators.freeUniqueIsoUnit
        (TauCeti.SheafOfModules.ringCatSheaf R) (I := PUnit.{u + 1})).symm ≪≫
      cokernelZeroIsoTarget.symm
  | succ m =>
    -- The Tag 01CJ complex for `φ` and `cokernel.π φ` in degree `m + 1`.
    set T : ShortComplex (SheafOfModules.{u} (Stacks.CategoryTheory.Sheaf.toRingCat J R)) :=
      Stacks.SheafOfModules.GradedAlgebra.symmetricPresentationShortComplex
        (Stacks.SheafOfModules.isSymmetricAlgebra_sheafifiedSymmetricAlgebra (Osharp := R) J
          (SheafOfModules.free (R := Stacks.CategoryTheory.Sheaf.toRingCat J R) I))
        ((Stacks.SheafOfModules.isSymmetricAlgebra_sheafifiedSymmetricAlgebra (Osharp := R) J
          (cokernel φ)).isUniversal.1)
        φ (cokernel.π φ) (cokernel.condition φ) (m : ℤ) ((m + 1 : ℕ) : ℤ) (by omega) with hTdef
    have hkey := Stacks.SheafOfModules.exact_and_epi_symmetricPresentationShortComplex (Osharp := R) φ
      (cokernel.π φ) (cokernel.condition φ) (ShortComplex.exact_cokernel φ)
      (m : ℤ) ((m + 1 : ℕ) : ℤ) (by omega) (by omega)
    have hT : T.Exact := hkey.1
    haveI : Epi T.g := hkey.2
    -- The degree-`m` and degree-`m+1` pieces of the symmetric algebra on the free sheaf
    -- on `I` are free on the multidegrees of that degree.
    have iso1 : (Stacks.SheafOfModules.sheafifiedSymmetricAlgebra (Osharp := R) J
          (SheafOfModules.free (R := Stacks.CategoryTheory.Sheaf.toRingCat J R) I)).piece (m : ℤ) ≅
        SheafOfModules.free (R := Stacks.CategoryTheory.Sheaf.toRingCat J R)
          {d : I →₀ ℕ | d.degree = m} :=
      ((Stacks.SheafOfModules.isSymmetricAlgebra_sheafifiedSymmetricAlgebra (Osharp := R) J
          (SheafOfModules.free (R := Stacks.CategoryTheory.Sheaf.toRingCat J R) I)).pieceIso
        (Stacks.SheafOfModules.sheafifiedAlgebras J (Osharp := R)
          (SheafOfModules.free (R := Stacks.CategoryTheory.Sheaf.toRingCat J R) I)).symmetric_isSymmetricAlgebra
        (m : ℤ)) ≪≫
      Stacks.SheafOfModules.symmetricPowerFreeIsoOfIso J m
        (Stacks.SheafOfModules.sheafifiedAlgebras J (Osharp := R)
          (SheafOfModules.free (R := Stacks.CategoryTheory.Sheaf.toRingCat J R) I)) (Iso.refl _)
    have iso2 : (Stacks.SheafOfModules.sheafifiedSymmetricAlgebra (Osharp := R) J
          (SheafOfModules.free (R := Stacks.CategoryTheory.Sheaf.toRingCat J R) I)).piece
          ((m + 1 : ℕ) : ℤ) ≅
        SheafOfModules.free (R := Stacks.CategoryTheory.Sheaf.toRingCat J R)
          {d : I →₀ ℕ | d.degree = m + 1} :=
      ((Stacks.SheafOfModules.isSymmetricAlgebra_sheafifiedSymmetricAlgebra (Osharp := R) J
          (SheafOfModules.free (R := Stacks.CategoryTheory.Sheaf.toRingCat J R) I)).pieceIso
        (Stacks.SheafOfModules.sheafifiedAlgebras J (Osharp := R)
          (SheafOfModules.free (R := Stacks.CategoryTheory.Sheaf.toRingCat J R) I)).symmetric_isSymmetricAlgebra
        ((m + 1 : ℕ) : ℤ)) ≪≫
      Stacks.SheafOfModules.symmetricPowerFreeIsoOfIso J (m + 1)
        (Stacks.SheafOfModules.sheafifiedAlgebras J (Osharp := R)
          (SheafOfModules.free (R := Stacks.CategoryTheory.Sheaf.toRingCat J R) I)) (Iso.refl _)
    have e₁ : T.X₁ ≅ SheafOfModules.free (R := Stacks.CategoryTheory.Sheaf.toRingCat J R)
        (K × {d : I →₀ ℕ | d.degree = m}) :=
      Stacks.SheafOfModules.tensorIsoFree J (Iso.refl _) iso1
    have e₂ : T.X₂ ≅ SheafOfModules.free (R := Stacks.CategoryTheory.Sheaf.toRingCat J R)
        {d : I →₀ ℕ | d.degree = m + 1} := iso2
    -- Compare the TauCeti symmetric power of the cokernel with the degree-`m+1` piece
    -- of the sheafified symmetric algebra: both are sheafifications of presheaves whose
    -- sections are the same power of the range of the generator inclusion.
    have hpres := presheafSymmetricPowerIsoSymPowInt R (m + 1) (cokernel φ).val
    have htarget : (SheafOfModules.symmetricPower R (m + 1)).obj (cokernel φ) ≅ T.X₃ :=
      (SheafOfModules.symmetricPowerIso (m + 1) (cokernel φ)) ≪≫
        (PresheafOfModules.sheafification
          (𝟙 (Stacks.CategoryTheory.Sheaf.toRingCat J R).obj)).mapIso hpres
    refine ⟨{d : I →₀ ℕ | d.degree = m + 1}, K × {d : I →₀ ℕ | d.degree = m},
      inferInstance, inferInstance, e₁.inv ≫ T.f ≫ e₂.hom, ⟨?_⟩⟩
    exact htarget ≪≫
      (hT.gIsCokernel.coconePointUniqueUpToIso (cokernelIsCokernel T.f)) ≪≫
      cokernel.mapIso T.f (e₁.inv ≫ T.f ≫ e₂.hom) e₁ e₂ (by simp)

end HodgeAtoms

end
