module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.conormal_sequence.conormal_to_pullback_differentials_map
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.RingTheory.Kaehler.Conormal

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped AlgebraicGeometry TensorProduct

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.conormal_sequence.chart_exactness.injective.affine_case"]
theorem conormal_sequence_chart_exactness_injective_affine_case
    (W Y : Scheme.{0})
    (pY : Y ⟶ Spec (CommRingCat.of ℂ))
    (pW : W ⟶ Spec (CommRingCat.of ℂ))
    (i : W ⟶ Y)
    (hcomp : i ≫ pY = pW)
    [IsAffine Y]
    [Smooth pW]
    [IsClosedImmersion i] :
    Function.Injective ((conormalToPullbackDifferentialsMap W Y pY i).app ⊤) := by
  let : W.Over (Spec (CommRingCat.of ℂ)) := ⟨pW⟩
  let : Y.Over (Spec (CommRingCat.of ℂ)) := ⟨pY⟩
  have : i.IsOver (Spec (CommRingCat.of ℂ)) := ⟨hcomp⟩
  let j : Y.affineOpens := ⟨⊤, isAffineOpen_top Y⟩
  have hVtop : i ⁻¹ᵁ j.val = (⊤ : W.Opens) := by ext x; simp [j]
  rw [← hVtop]
  set V := i ⁻¹ᵁ j.val
  have hVaff : IsAffineOpen V := j.property.preimage i
  set A := Γ(Y, j.val)
  set B := Γ(W, V)
  let : Algebra A B := (i.appLE j.val V le_rfl).hom.toAlgebra
  let : Algebra ℂ A := ((Y.baseRingToStructurePresheaf ℂ).app (op j.val)).hom.toAlgebra
  let : Algebra ℂ B := ((W.baseRingToStructurePresheaf ℂ).app (op V)).hom.toAlgebra
  have : IsScalarTower ℂ A B :=
    Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_appLE ℂ i j.val V le_rfl
  set J := RingHom.ker (algebraMap A B)
  have halg : ∀ a : A, algebraMap A B a = i.app j.val a := fun a => by
    rw [RingHom.algebraMap_toAlgebra, ← Scheme.Hom.app_eq_appLE]
  have hsurj : Function.Surjective (algebraMap A B) := by
    intro b
    obtain ⟨a, ha⟩ := i.app_surjective j.val j.property b
    exact ⟨a, (halg a).trans ha⟩
  let idealSectionsEquiv : Γ(i.ker.sheaf, j.val) ≃ₗ[A] J :=
    (i.ker.sheafSectionsEquiv j.val).trans (LinearEquiv.ofEq _ _ (by
      ext a
      change a ∈ i.ker.sections j.val ↔ algebraMap A B a = 0
      rw [halg]
      exact Scheme.Hom.mem_ker_sections_iff i))
  let quotientEquivSections : (A ⧸ J) ≃ₗ[A] B :=
    (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId A B) hsurj).toLinearEquiv
  let : Module A Γ((Scheme.Modules.pullback i).obj i.ker.sheaf, V) :=
    Module.compHom _ (algebraMap A B)
  have : IsScalarTower A B Γ((Scheme.Modules.pullback i).obj i.ker.sheaf, V) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let affinePullbackIdeal :
      Γ(i.ker.sheaf, j.val) →ₗ[A] Γ((Scheme.Modules.pullback i).obj i.ker.sheaf, V) :=
    { toFun := i.pullbackSectionsLE i.ker.sheaf j.val V le_rfl
      map_add' := map_add _
      map_smul' := (i.pullbackSectionsLE i.ker.sheaf j.val V le_rfl).map_smulₛₗ }
  have hbc : IsBaseChange B affinePullbackIdeal :=
    i.isBaseChange_pullbackSectionsLE i.ker.sheaf j.property hVaff le_rfl
      (fun _ ↦ rfl) _ (fun _ ↦ rfl)
  let affineConormalEquiv :
      Ideal.Cotangent J ≃ₗ[A] Γ((Scheme.Modules.pullback i).obj i.ker.sheaf, V) :=
    (TensorProduct.quotTensorEquivQuotSMul J J).symm.trans
      ((TensorProduct.congr quotientEquivSections idealSectionsEquiv.symm).trans
        (hbc.equiv.restrictScalars A))
  have haff_toCot : ∀ s : Γ(i.ker.sheaf, j.val),
      affineConormalEquiv (Ideal.toCotangent J (idealSectionsEquiv s)) =
        i.pullbackSections i.ker.sheaf j.val s := by
    intro s
    have h₁ : quotientEquivSections 1 = 1 :=
      (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId A B) hsurj).map_one
    have h₂ (y : J) :
        (TensorProduct.quotTensorEquivQuotSMul J J).symm (Ideal.toCotangent J y) = 1 ⊗ₜ[A] y :=
      TensorProduct.quotTensorEquivQuotSMul_symm_mk J y
    simp only [affineConormalEquiv, LinearEquiv.trans_apply, h₂, TensorProduct.congr_tmul, h₁,
      LinearEquiv.restrictScalars_apply, LinearEquiv.symm_apply_apply, IsBaseChange.equiv_tmul,
      one_smul]
    exact Scheme.Hom.pullbackSectionsLE_self i i.ker.sheaf j.val s
  let eCon : Iso (C := W.Modules) i.conormal.obj ((Scheme.Modules.pullback i).obj i.ker.sheaf) :=
    i.conormalObjIsoPullbackKer
  set Ω := Y.relativeDifferentials ℂ
  let fKer : Quiver.Hom (V := W.Modules) ((Scheme.Modules.pullback i).obj i.ker.sheaf)
      ((Scheme.Modules.pullback i).obj Ω) := eCon.inv ≫ conormalToPullbackDifferentialsMap W Y pY i
  have hfKer_pullback : ∀ s : Γ(i.ker.sheaf, j.val),
      fKer.app V (i.pullbackSections i.ker.sheaf j.val s) =
        i.pullbackSections Ω j.val ((Y.universalDerivation ℂ).d (X := op j.val)
          (i.ker.sheafι.app j.val s)) := by
    intro s
    set adj := Scheme.Modules.pullbackPushforwardAdjunction i
    set η := adj.unit.app (SheafOfModules.unit Y.ringCatSheaf)
    set I : Y.Modules := Limits.kernel η
    set ψ : I ⟶ (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj Ω) :=
      Classical.choose (ExistsUnique.exists
        (conormalToPullbackDifferentialsAdjointMapExistsUnique W Y pY i))
    have hψ : ∀ (U : Y.Opens) (s : Γ(I, U)),
        ψ.app U s = ((adj.unit.app Ω).app U)
          ((Y.universalDerivation ℂ).d (X := op U) ((Limits.kernel.ι η).app U s)) :=
      Classical.choose_spec (ExistsUnique.exists
        (conormalToPullbackDifferentialsAdjointMapExistsUnique W Y pY i))
    have hsheafι : i.ker.sheafι ≫ η = 0 := by
      rw [← cancel_mono ((Scheme.Modules.pushforward i).map
        (Scheme.Modules.pullbackObjUnitIso i).hom), Limits.zero_comp]
      have η_comp : η ≫ (Scheme.Modules.pushforward i).map (Scheme.Modules.pullbackObjUnitIso i).hom =
          SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom := by
        rw [← Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom,
          Adjunction.homEquiv_unit]
        rfl
      erw [Category.assoc, η_comp]
      apply SheafOfModules.Hom.ext
      apply PresheafOfModules.Hom.ext
      funext U
      ext t
      exact (Scheme.Hom.mem_ker_sections_iff i).1 (i.ker.sheafι_app_mem U.unop t)
    let l : i.ker.sheaf ⟶ I := Limits.kernel.lift η i.ker.sheafι hsheafι
    have hiso : eCon.inv ≫ (HodgeAtoms.conormalSheafKernelUnitIso i).hom =
        (Scheme.Modules.pullback i).map l := by
      dsimp [HodgeAtoms.conormalSheafKernelUnitIso, eCon]
      rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have hcomp_fKer : fKer =
        (adj.homEquiv i.ker.sheaf ((Scheme.Modules.pullback i).obj Ω)).symm (l ≫ ψ) := by
      dsimp [fKer, conormalToPullbackDifferentialsMap]
      rw [← Category.assoc, hiso]
      exact (adj.homEquiv_naturality_left_symm l ψ).symm
    rw [hcomp_fKer]
    have hunit := (adj.homEquiv i.ker.sheaf ((Scheme.Modules.pullback i).obj Ω)).apply_symm_apply (l ≫ ψ)
    rw [Adjunction.homEquiv_unit] at hunit
    rw [Scheme.Hom.pullbackSections_apply]
    have h' := congrArg (fun f : i.ker.sheaf ⟶ (Scheme.Modules.pushforward i).obj
        ((Scheme.Modules.pullback i).obj Ω) ↦ f.app j.val) hunit
    rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app] at h'
    have h1 := ConcreteCategory.congr_hom h' s
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h1
    have hkl : (Limits.kernel.ι η).app j.val (l.app j.val s) = i.ker.sheafι.app j.val s := by
      have hk := congrArg (fun f : i.ker.sheaf ⟶ SheafOfModules.unit Y.ringCatSheaf ↦ f.app j.val)
        (Limits.kernel.lift_ι η i.ker.sheafι hsheafι)
      rw [Scheme.Modules.Hom.comp_app] at hk
      exact ConcreteCategory.congr_hom hk s
    refine h1.trans ?_
    rw [ConcreteCategory.comp_apply, hψ j.val (l.app j.val s), hkl]
    exact (Scheme.Hom.pullbackSections_apply i Ω j.val _).symm
  have hcomm : ∀ x : Ideal.Cotangent J,
      fKer.app V (affineConormalEquiv x) =
        TauCeti.AlgebraicGeometry.pullbackRelativeDifferentialsSectionsEquiv ℂ i j
          ⟨V, hVaff⟩ le_rfl
          (KaehlerDifferential.kerCotangentToTensor ℂ A B x) := by
    intro x
    obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective J x
    obtain ⟨s, rfl⟩ := idealSectionsEquiv.surjective x
    rw [haff_toCot, hfKer_pullback s, KaehlerDifferential.kerCotangentToTensor_toCotangent,
      TauCeti.AlgebraicGeometry.pullbackRelativeDifferentialsSectionsEquiv_tmul_D, one_smul]
    change i.pullbackSections (Y.relativeDifferentials ℂ) j.val
        ((Y.universalDerivation ℂ).d (X := op j.val) (i.ker.sheafι.app j.val s)) =
      i.pullbackSectionsLE (Y.relativeDifferentials ℂ) j.val V le_rfl
        ((Y.universalDerivation ℂ).d (X := op j.val) (idealSectionsEquiv s).1)
    have hsval : (idealSectionsEquiv s).1 = i.ker.sheafι.app j.val s := by
      simp [idealSectionsEquiv, Scheme.IdealSheafData.coe_sheafSectionsEquiv_apply]
    rw [hsval]
    exact (Scheme.Hom.pullbackSectionsLE_self i (Y.relativeDifferentials ℂ) j.val _).symm
  have : Smooth (W ↘ Spec (CommRingCat.of ℂ)) := ‹Smooth pW›
  have hSmooth : Algebra.Smooth ℂ B :=
    RingHom.smooth_algebraMap.mp
      (TauCeti.AlgebraicGeometry.smooth_baseRingToStructurePresheaf_app ℂ hVaff)
  let : Algebra.FormallySmooth ℂ B := hSmooth.formallySmooth
  have hfKer_inj : Function.Injective (fKer.app V) := by
    intro x y h
    obtain ⟨a, rfl⟩ := affineConormalEquiv.surjective x
    obtain ⟨b, rfl⟩ := affineConormalEquiv.surjective y
    rw [hcomm a, hcomm b] at h
    exact congrArg affineConormalEquiv
      (KaehlerDifferential.kerCotangentToTensor_injective_of_formallySmooth hsurj
        ((TauCeti.AlgebraicGeometry.pullbackRelativeDifferentialsSectionsEquiv ℂ i j
          ⟨V, hVaff⟩ le_rfl).injective h))
  intro x y hxy
  have h1 : fKer.app V (Scheme.Modules.Hom.app eCon.hom V x) =
      fKer.app V (Scheme.Modules.Hom.app eCon.hom V y) := by
    have hcomp_app : ∀ z, fKer.app V (Scheme.Modules.Hom.app eCon.hom V z) =
        (conormalToPullbackDifferentialsMap W Y pY i).app V z := fun z => by
      have h0 : Scheme.Modules.Hom.app (eCon.hom ≫ fKer) V z =
          (conormalToPullbackDifferentialsMap W Y pY i).app V z := by
        change Scheme.Modules.Hom.app (eCon.hom ≫ eCon.inv ≫
          conormalToPullbackDifferentialsMap W Y pY i) V z = _
        rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      exact (ConcreteCategory.congr_hom (Scheme.Modules.Hom.comp_app eCon.hom fKer (U := V)) z).symm.trans h0
    rw [hcomp_app x, hcomp_app y]
    exact hxy
  have h2 := hfKer_inj h1
  have h3 := congrArg (Scheme.Modules.Hom.app eCon.inv V) h2
  have hinv : ∀ z, Scheme.Modules.Hom.app eCon.inv V (Scheme.Modules.Hom.app eCon.hom V z) = z := fun z => by
    have h0 : Scheme.Modules.Hom.app (eCon.hom ≫ eCon.inv) V z = z := by
      rw [Iso.hom_inv_id]; rfl
    exact (ConcreteCategory.congr_hom (Scheme.Modules.Hom.comp_app eCon.hom eCon.inv (U := V)) z).symm.trans h0
  simpa [hinv] using h3

end HodgeAtoms
