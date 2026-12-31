module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_equivalence
public import StacksCore.CategoryTheory.Abelian.SerreClass.Weak
import StacksFrontier.AlgebraicGeometry.FormalGeometry.DerivedCompletionRinged.ExtendedCech

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite

universe uC vC w

variable {C : Type uC} [Category.{vC} C] {J : GrothendieckTopology C}
  {R S : Sheaf J RingCat.{w}}
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ W : C, HasWeakSheafify (J.over W) AddCommGrpCat.{w}]
  [∀ W : C, (J.over W).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ W : C, HasSheafify (J.over W) AddCommGrpCat.{w}]

/-- Quasi-coherence transports along an isomorphism of sheaves of rings: restriction of
scalars along the isomorphism carries quasi-coherent modules to quasi-coherent modules. -/
lemma isQuasicoherent_restrictScalars_of_iso (e : R ≅ S) {M : SheafOfModules.{w} S}
    (hM : M.IsQuasicoherent) :
    ((SheafOfModules.restrictScalars e.hom).obj M).IsQuasicoherent := by
  obtain ⟨q⟩ := hM.nonempty_quasicoherentData
  refine ⟨⟨{ I := q.I, X := q.X, coversTop := q.coversTop, presentation := fun i => ?_ }⟩⟩
  have hrr : ((SheafOfModules.restrictScalars e.hom).obj M).over (q.X i) =
      (SheafOfModules.restrictScalars
        ((J.overPullback RingCat.{w} (q.X i)).map e.hom)).obj (M.over (q.X i)) := rfl
  rw [hrr]
  haveI : CategoryTheory.Limits.PreservesColimitsOfSize.{w, w}
      (SheafOfModules.restrictScalars ((J.overPullback RingCat.{w} (q.X i)).map e.hom)) := by
    have h : CategoryTheory.Limits.PreservesColimitsOfSize.{w, w}
        ((sheafRestrictEquiv ((J.overPullback RingCat.{w} (q.X i)).mapIso e)).functor :
          SheafOfModules.{w} (S.over (q.X i)) ⥤ SheafOfModules.{w} (R.over (q.X i))) :=
      inferInstance
    exact h
  exact (q.presentation i).map _
    (Stacks.SheafOfModules.unitIsoRestrictScalarsUnit
      ((J.overPullback RingCat.{w} (q.X i)).mapIso e))

/-- Quasi-coherent modules form a weak Serre subcategory over `S` if they do over `R`
and `R ≅ S` is an isomorphism of sheaves of rings. -/
lemma isWeakSerreClass_isQuasicoherent_of_iso (e : R ≅ S)
    [hR : Stacks.CategoryTheory.ObjectProperty.IsWeakSerreClass
      (SheafOfModules.isQuasicoherent R)] :
    Stacks.CategoryTheory.ObjectProperty.IsWeakSerreClass
      (SheafOfModules.isQuasicoherent S) := by
  have qc_of_iso {R' : Sheaf J RingCat.{w}} {M N : SheafOfModules.{w} R'} (ε : M ≅ N)
      (hM : M.IsQuasicoherent) : N.IsQuasicoherent := by
    obtain ⟨q⟩ := hM.nonempty_quasicoherentData
    exact ⟨⟨q.ofIsIso ε.hom⟩⟩
  haveI : Limits.PreservesFiniteLimits (SheafOfModules.restrictScalars e.hom) :=
    (sheafRestrictEquivalence e).2.1
  haveI : Limits.PreservesFiniteColimits (SheafOfModules.restrictScalars e.hom) :=
    (sheafRestrictEquivalence e).2.2
  haveI : Limits.PreservesFiniteLimits (SheafOfModules.restrictScalars e.inv) :=
    (sheafRestrictEquivalence e.symm).2.1
  haveI : Limits.PreservesFiniteColimits (SheafOfModules.restrictScalars e.inv) :=
    (sheafRestrictEquivalence e.symm).2.2
  obtain ⟨Z0, hZ0, hZqc⟩ := hR.toContainsZero.exists_zero
  haveI : CategoryTheory.ObjectProperty.IsClosedUnderIsomorphisms
      (SheafOfModules.isQuasicoherent S) :=
    ⟨fun ε hM => qc_of_iso ε hM⟩
  haveI : CategoryTheory.ObjectProperty.ContainsZero
      (SheafOfModules.isQuasicoherent S) :=
    ⟨⟨(SheafOfModules.restrictScalars e.inv).obj Z0,
      ⟨Functor.map_isZero _ hZ0, isQuasicoherent_restrictScalars_of_iso e.symm hZqc⟩⟩⟩
  haveI : CategoryTheory.ObjectProperty.IsClosedUnderKernels
      (SheafOfModules.isQuasicoherent R) := hR.toIsClosedUnderKernels
  haveI : CategoryTheory.ObjectProperty.IsClosedUnderCokernels
      (SheafOfModules.isQuasicoherent R) := hR.toIsClosedUnderCokernels
  haveI : CategoryTheory.ObjectProperty.IsClosedUnderKernels
      (SheafOfModules.isQuasicoherent S) := ⟨fun _ hM => by
    cases hM with
    | of_isLimit f k hk hf =>
      have hker : ((SheafOfModules.restrictScalars e.hom).obj (Limits.kernel f)).IsQuasicoherent :=
        qc_of_iso (asIso (Limits.kernelComparison f
          (SheafOfModules.restrictScalars e.hom))).symm
          (CategoryTheory.ObjectProperty.prop_kernel _
            ((SheafOfModules.restrictScalars e.hom).map f)
            (isQuasicoherent_restrictScalars_of_iso e hf.1)
            (isQuasicoherent_restrictScalars_of_iso e hf.2))
      have hqcS : (Limits.kernel f).IsQuasicoherent :=
        qc_of_iso ((sheafRestrictEquiv e).unitIso.app (Limits.kernel f)).symm
          (isQuasicoherent_restrictScalars_of_iso e.symm hker)
      exact qc_of_iso (hk.conePointUniqueUpToIso (Limits.kernelIsKernel f)).symm hqcS⟩
  haveI : CategoryTheory.ObjectProperty.IsClosedUnderCokernels
      (SheafOfModules.isQuasicoherent S) := ⟨fun _ hM => by
    cases hM with
    | of_isColimit f c hc hf =>
      have hcok : ((SheafOfModules.restrictScalars e.hom).obj (Limits.cokernel f)).IsQuasicoherent :=
        qc_of_iso (asIso (Limits.cokernelComparison f
          (SheafOfModules.restrictScalars e.hom)))
          (CategoryTheory.ObjectProperty.prop_cokernel _
            ((SheafOfModules.restrictScalars e.hom).map f)
            (isQuasicoherent_restrictScalars_of_iso e hf.1)
            (isQuasicoherent_restrictScalars_of_iso e hf.2))
      have hqcS : (Limits.cokernel f).IsQuasicoherent :=
        qc_of_iso ((sheafRestrictEquiv e).unitIso.app (Limits.cokernel f)).symm
          (isQuasicoherent_restrictScalars_of_iso e.symm hcok)
      exact qc_of_iso (hc.coconePointUniqueUpToIso (Limits.cokernelIsCokernel f)).symm hqcS⟩
  haveI : Limits.PreservesFiniteLimits (sheafRestrictEquiv e).functor := inferInstance
  haveI : Limits.PreservesFiniteColimits (sheafRestrictEquiv e).functor := inferInstance
  haveI : CategoryTheory.ObjectProperty.IsClosedUnderExtensions
      (SheafOfModules.isQuasicoherent S) := ⟨fun {S' } hS' h₁ h₃ => by
    haveI := hS'.mono_f
    haveI := hS'.epi_g
    haveI : Mono ((sheafRestrictEquiv e).functor.map S'.f) :=
      CategoryTheory.Preadditive.mono_of_isZero_kernel _
        ((Functor.map_isZero _
          (Limits.isZero_kernel_of_mono S'.f)).of_iso
            (asIso (Limits.kernelComparison S'.f _)).symm)
    haveI : Epi ((sheafRestrictEquiv e).functor.map S'.g) :=
      CategoryTheory.Preadditive.epi_of_isZero_cokernel _
        ((Functor.map_isZero _
          (Limits.isZero_cokernel_of_epi S'.g)).of_iso
            (asIso (Limits.cokernelComparison S'.g _)))
    have hqc : ((SheafOfModules.restrictScalars e.hom).obj S'.X₂).IsQuasicoherent :=
      hR.toIsClosedUnderExtensions.prop_X₂_of_shortExact
        (hS'.map (sheafRestrictEquiv e).functor)
        (isQuasicoherent_restrictScalars_of_iso e h₁)
        (isQuasicoherent_restrictScalars_of_iso e h₃)
    exact qc_of_iso ((sheafRestrictEquiv e).unitIso.app S'.X₂).symm
      (isQuasicoherent_restrictScalars_of_iso e.symm hqc)⟩
  exact {}

end HodgeAtoms.Stack
