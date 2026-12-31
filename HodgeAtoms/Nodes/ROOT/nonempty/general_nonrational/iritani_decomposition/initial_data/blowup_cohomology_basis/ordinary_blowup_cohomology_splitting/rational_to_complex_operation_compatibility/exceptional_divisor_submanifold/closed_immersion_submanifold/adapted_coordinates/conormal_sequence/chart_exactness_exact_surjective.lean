module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.conormal_sequence.conormal_to_pullback_differentials_map
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import TauCeti.AlgebraicGeometry.Modules.Differentials.ClosedImmersion
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.RingTheory.Kaehler.Conormal

open CategoryTheory AlgebraicGeometry Opposite
open scoped AlgebraicGeometry TensorProduct

public section

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency.types false in
private lemma conormalToPullbackDifferentialsMap_comp_app_pullbackSections
    (W Y : Scheme.{0})
    (pY : Y ⟶ Spec (CommRingCat.of ℂ))
    (i : W ⟶ Y) [IsClosedImmersion i]
    (U : Y.Opens) (s : Γ(i.ker.sheaf, U)) :
    letI : Y.Over (Spec (CommRingCat.of ℂ)) := ⟨pY⟩
    let eCon : Iso (C := W.Modules) i.conormal.obj ((Scheme.Modules.pullback i).obj i.ker.sheaf) :=
      i.conormalObjIsoPullbackKer
    Scheme.Modules.Hom.app (eCon.inv ≫ conormalToPullbackDifferentialsMap W Y pY i) (i ⁻¹ᵁ U)
        (i.pullbackSections i.ker.sheaf U s) =
      i.pullbackSections (Y.relativeDifferentials ℂ) U
        ((Y.universalDerivation ℂ).d (X := op U) (i.ker.sheafι.app U s)) := by
  let : Y.Over (Spec (CommRingCat.of ℂ)) := ⟨pY⟩
  let eCon : Iso (C := W.Modules) i.conormal.obj ((Scheme.Modules.pullback i).obj i.ker.sheaf) :=
    i.conormalObjIsoPullbackKer
  set Ω := Y.relativeDifferentials ℂ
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
    funext V
    ext t
    exact (Scheme.Hom.mem_ker_sections_iff i).1 (i.ker.sheafι_app_mem V.unop t)
  let l : i.ker.sheaf ⟶ I := Limits.kernel.lift η i.ker.sheafι hsheafι
  have hiso : eCon.inv ≫ (HodgeAtoms.conormalSheafKernelUnitIso i).hom =
      (Scheme.Modules.pullback i).map l := by
    dsimp [HodgeAtoms.conormalSheafKernelUnitIso, eCon]
    rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hcomp : eCon.inv ≫ conormalToPullbackDifferentialsMap W Y pY i =
      (adj.homEquiv i.ker.sheaf ((Scheme.Modules.pullback i).obj Ω)).symm (l ≫ ψ) := by
    dsimp [conormalToPullbackDifferentialsMap]
    rw [← Category.assoc, hiso]
    exact (adj.homEquiv_naturality_left_symm l ψ).symm
  dsimp only
  rw [hcomp]
  have hunit := (adj.homEquiv i.ker.sheaf ((Scheme.Modules.pullback i).obj Ω)).apply_symm_apply (l ≫ ψ)
  rw [Adjunction.homEquiv_unit] at hunit
  rw [Scheme.Hom.pullbackSections_apply]
  have h' := congrArg (fun f : i.ker.sheaf ⟶ (Scheme.Modules.pushforward i).obj
      ((Scheme.Modules.pullback i).obj Ω) ↦ f.app U) hunit
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app] at h'
  have h1 := ConcreteCategory.congr_hom h' s
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h1
  have hkl : (Limits.kernel.ι η).app U (l.app U s) = i.ker.sheafι.app U s := by
    have hk := congrArg (fun f : i.ker.sheaf ⟶ SheafOfModules.unit Y.ringCatSheaf ↦ f.app U)
      (Limits.kernel.lift_ι η i.ker.sheafι hsheafι)
    rw [Scheme.Modules.Hom.comp_app] at hk
    exact ConcreteCategory.congr_hom hk s
  refine h1.trans ?_
  rw [ConcreteCategory.comp_apply, hψ U (l.app U s), hkl]
  exact (Scheme.Hom.pullbackSections_apply i Ω U _).symm

set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.conormal_sequence.chart_exactness.exact_surjective"]
theorem conormal_sequence_chart_exactness_exact_surjective
    (W Y : Scheme.{0})
    (pY : Y ⟶ Spec (CommRingCat.of ℂ))
    (pW : W ⟶ Spec (CommRingCat.of ℂ))
    (i : W ⟶ Y)
    (hcomp : i ≫ pY = pW)
    [Smooth pY] [Smooth pW]
    [QuasiCompact pY] [LocallyOfFiniteType pY]
    [QuasiCompact pW] [LocallyOfFiniteType pW]
    [IsClosedImmersion i] :
    let f := conormalToPullbackDifferentialsMap W Y pY i
    let g := (letI : W.Over (Spec (CommRingCat.of ℂ)) := ⟨pW⟩;
      letI : Y.Over (Spec (CommRingCat.of ℂ)) := ⟨pY⟩;
      letI : i.IsOver (Spec (CommRingCat.of ℂ)) := ⟨hcomp⟩;
      TauCeti.AlgebraicGeometry.cotangentMap ℂ i)
    ∀ (j : Y.affineOpens),
      Function.Exact (f.app (i ⁻¹ᵁ (j : Y.Opens))) (g.app (i ⁻¹ᵁ (j : Y.Opens))) ∧
      Function.Surjective (g.app (i ⁻¹ᵁ (j : Y.Opens))) := by
  intro f g j
  let : W.Over (Spec (CommRingCat.of ℂ)) := ⟨pW⟩
  let : Y.Over (Spec (CommRingCat.of ℂ)) := ⟨pY⟩
  have : i.IsOver (Spec (CommRingCat.of ℂ)) := ⟨hcomp⟩
  refine ⟨?_, TauCeti.AlgebraicGeometry.surjective_cotangentMap_app_preimage ℂ i j⟩
  set V := i ⁻¹ᵁ j.val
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
    i.isBaseChange_pullbackSectionsLE i.ker.sheaf j.property (j.property.preimage i) le_rfl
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
  let fKer : Quiver.Hom (V := W.Modules) ((Scheme.Modules.pullback i).obj i.ker.sheaf)
      ((Scheme.Modules.pullback i).obj (Y.relativeDifferentials ℂ)) := eCon.inv ≫ f
  have hcomm : ∀ x : Ideal.Cotangent J,
      fKer.app V (affineConormalEquiv x) =
        TauCeti.AlgebraicGeometry.pullbackRelativeDifferentialsSectionsEquiv ℂ i j
          ⟨V, j.property.preimage i⟩ le_rfl
          (KaehlerDifferential.kerCotangentToTensor ℂ A B x) := by
    intro x
    obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective J x
    obtain ⟨s, rfl⟩ := idealSectionsEquiv.surjective x
    rw [haff_toCot, conormalToPullbackDifferentialsMap_comp_app_pullbackSections,
      KaehlerDifferential.kerCotangentToTensor_toCotangent,
      TauCeti.AlgebraicGeometry.pullbackRelativeDifferentialsSectionsEquiv_tmul_D, one_smul]
    change i.pullbackSections (Y.relativeDifferentials ℂ) j.val
        ((Y.universalDerivation ℂ).d (X := op j.val) (i.ker.sheafι.app j.val s)) =
      i.pullbackSectionsLE (Y.relativeDifferentials ℂ) j.val V le_rfl
        ((Y.universalDerivation ℂ).d (X := op j.val) (idealSectionsEquiv s).1)
    have hsval : (idealSectionsEquiv s).1 = i.ker.sheafι.app j.val s := by
      simp [idealSectionsEquiv, Scheme.IdealSheafData.coe_sheafSectionsEquiv_apply]
    rw [hsval]
    exact (Scheme.Hom.pullbackSectionsLE_self i (Y.relativeDifferentials ℂ) j.val _).symm
  intro y
  let e := TauCeti.AlgebraicGeometry.pullbackRelativeDifferentialsSectionsEquiv ℂ i j
    ⟨V, j.property.preimage i⟩ le_rfl
  obtain ⟨ω, rfl⟩ := e.surjective y
  rw [TauCeti.AlgebraicGeometry.cotangentMap_app_pullbackRelativeDifferentialsSectionsEquiv ℂ i j
    ⟨V, j.property.preimage i⟩ le_rfl,
    ← map_zero (TauCeti.AlgebraicGeometry.relativeDifferentialsSectionsEquiv ℂ W
      ⟨V, j.property.preimage i⟩),
    (TauCeti.AlgebraicGeometry.relativeDifferentialsSectionsEquiv ℂ W
      ⟨V, j.property.preimage i⟩).injective.eq_iff,
    KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange ℂ A B hsurj ω]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨(Scheme.Modules.Hom.app eCon.inv V) (affineConormalEquiv x), ?_⟩
    have hcomp_app : Scheme.Modules.Hom.app fKer V (affineConormalEquiv x) =
        f.app V (Scheme.Modules.Hom.app eCon.inv V (affineConormalEquiv x)) := by
      change Scheme.Modules.Hom.app (eCon.inv ≫ f) V (affineConormalEquiv x) = _
      rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    rw [← hcomp_app, hcomm x]
  · rintro ⟨z, hz⟩
    obtain ⟨x, hx⟩ := affineConormalEquiv.surjective (Scheme.Modules.Hom.app eCon.hom V z)
    have hcomp_app : Scheme.Modules.Hom.app fKer V (affineConormalEquiv x) = f.app V z := by
      rw [hx]
      have h1 : Scheme.Modules.Hom.app (eCon.hom ≫ fKer) V z = f.app V z := by
        change Scheme.Modules.Hom.app (eCon.hom ≫ eCon.inv ≫ f) V z = f.app V z
        rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      exact (ConcreteCategory.congr_hom (Scheme.Modules.Hom.comp_app eCon.hom fKer (U := V)) z).symm.trans h1
    rw [← hcomp_app, hcomm x] at hz
    exact ⟨x, e.injective hz⟩

end HodgeAtoms
